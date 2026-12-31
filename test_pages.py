import unittest

import pages

SOURCE = """\
/-! # A module -/

namespace Lib

variable {α : Type}

namespace Inner

/-- Doc. -/
@[simp]
theorem one (h : (x := 1) = y) :
    a = b := by
  simp

private theorem hidden : True := trivial

def two : Nat → Nat
  | 0 => 1
  | n + 1 => n

end Inner

theorem _root_.Other.three : True ∧
    True := ⟨trivial, trivial⟩
theorem four : True := trivial

end Lib
"""

TOUR = """\
/- licence -/
import Lib

/-!
# Start
It's "quoted" and `Lib.four`.
-/

namespace LibTest

/-- A check. -/
example : True := by
  trivial
  trivial
  trivial
  trivial
  trivial
  trivial

/-- info: 3 -/
#guard_msgs in
#eval 1 + 2

end LibTest
"""


class Reading(unittest.TestCase):
    def setUp(self):
        import pathlib, tempfile

        self.dir = tempfile.TemporaryDirectory()
        path = pathlib.Path(self.dir.name) / "Lib" / "A.lean"
        path.parent.mkdir()
        path.write_text(SOURCE)
        self.doc, found = pages.declarations(path, "Lib")
        self.found = {d["name"]: d for d in found}

    def tearDown(self):
        self.dir.cleanup()

    def test_names_and_statements(self):
        self.assertEqual(self.doc, "# A module")
        self.assertEqual(list(self.found), ["Lib.Inner.one", "Lib.Inner.two", "Other.three", "Lib.four"])
        one = self.found["Lib.Inner.one"]
        self.assertEqual(one["doc"], "Doc.")
        self.assertTrue(one["code"].endswith("a = b"))
        self.assertIn("n + 1 => n", self.found["Lib.Inner.two"]["code"])

    def test_tour(self):
        code = pages.Code(self.found, "/lib/reference/")
        out = pages.tour(TOUR, pages.Text(code), code)
        self.assertIn('<h2 id="start">Start</h2>', out)
        self.assertIn("It’s “quoted”", out)
        self.assertIn('href="/lib/reference/#Lib.four"', out)
        self.assertIn("Proof, 7 lines", out)
        self.assertIn('class="output"><code>3</code>', out)
        self.assertNotIn("LibTest", out)
        self.assertNotIn("licence", out)

    def test_links(self):
        code = pages.Code(["Lib.A.box", "Lib.four"])
        self.assertIsNone(code.target(".box"))
        self.assertNotIn("<a", code.html("f (.box p)"))
        self.assertEqual(code.target("h.four"), "Lib.four")
        self.assertNotIn("<a", code.html("#four x"))
        self.assertIn("<a", code.html("four x"))
        self.assertIsNone(pages.Code(["Lib.A.box", "Lib.B.box"]).target("box"))


class Figures(unittest.TestCase):
    def test_figure(self):
        out = pages.figure('a (0,0) "A" "note"\nb (1,0)\na -> b "f" .dashed\na -> a\ncaption: The `map`.')
        self.assertEqual(out.count("<ellipse"), 2)
        self.assertEqual(out.count('class="edge'), 3)
        self.assertIn("<code>map</code>", out)

    def test_mistakes_are_reported(self):
        for text in ("a (0,0)\na -> b", "a (0,0)\nnonsense", ""):
            with self.assertRaises(SystemExit):
                pages.figure(text)


if __name__ == "__main__":
    unittest.main()
