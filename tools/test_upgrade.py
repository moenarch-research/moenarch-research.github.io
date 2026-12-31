import unittest

import upgrade

PLAIN = '''name = "A"

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.37.1"

[[lean_lib]]
name = "A"
'''
OURS = '''name = "B"

[[require]]
name = "ModalLogic"
git = "https://github.com/moenarch-research/modal-logic"
rev = "v0.1.0"

[[lean_lib]]
name = "B"
'''


class Upgrade(unittest.TestCase):
    def test_only_mathlib_changes(self):
        new = upgrade.lakefile(OURS.replace("[[lean_lib]]", PLAIN[PLAIN.index("[[require]]"):PLAIN.index("[[lean_lib]]")] + "[[lean_lib]]"),
                               "v4.38.0", False)
        self.assertIn('rev = "v4.38.0"', new)
        self.assertIn('rev = "v0.1.0"', new)
        self.assertNotIn("v4.37.1", new)

    def test_plain(self):
        self.assertEqual(upgrade.lakefile(PLAIN, "v4.38.0-rc2", False), PLAIN.replace("v4.37.1", "v4.38.0-rc2"))

    def test_library_on_a_library_needs_its_release(self):
        with self.assertRaises(ValueError):
            upgrade.lakefile(OURS, "v4.38.0", False)

    def test_trial_puts_mathlib_last(self):
        new = upgrade.lakefile(OURS, "v4.38.0", True)
        self.assertLess(new.index('name = "ModalLogic"'), new.index('name = "mathlib"'))
        self.assertLess(new.index('name = "mathlib"'), new.index("[[lean_lib]]"))
        self.assertIn('rev = "v0.1.0"', new)

    def test_unknown_library(self):
        with self.assertRaises(ValueError):
            upgrade.lakefile('name = "C"\n', "v4.38.0", True)

    def test_readme(self):
        self.assertEqual(upgrade.readme("Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names", "v4.38.0"),
                         "Version 0.1.0 is built with Lean 4.38.0 and Mathlib v4.38.0. Names")


if __name__ == "__main__":
    unittest.main()
