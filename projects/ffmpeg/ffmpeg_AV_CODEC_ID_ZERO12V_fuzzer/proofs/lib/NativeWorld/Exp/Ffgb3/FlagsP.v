(* SPDX-License-Identifier: MIT *)
(* FlagsP: DEFINITIONS only.
   Content: set_a g S (a contract with its integer argument list replaced) and a3 fl (c, f, w, ht) = [c; f; fl];
   the flags-generalised contracts of revision 3 are set_a (a3 fl) S_old (at fl = 0 the old contract, by reflexivity).
   Template of the three-plane buffer-path set ffgb3 (ProofKit, FFmpeg/Composition/Ffgb3), rendered into a decoder
   root by stage_canon.py --set ffgb3 as theories/Harness/NativeExecution/Ffgb3/FlagsP.v (logical
   NativeWorld.Exp.Ffgb3.FlagsP); substitutions ZERO12V_fuzzer / ZERO12V only.  Requires the decode-rule set canon rendered
   in the same root (GbFmt, Fg2SpecP, FfgbP, FfgbEP) and the decoder-local NativeWorld.Exp.Canon.Params.
   Descends from CLJR (in-progress-proofs/ffmpeg-cljr-main) theories/new;
   generator chain: runs/sets-rev3/ffgb3/scripts/mk_flags.py (job sets-rev3b; asserted edits).
   Template made by runs/ffgb-template/scripts/mk_templates.py.  Comments below that name format 7 / codec 36 / 411
   are inherited from the CLJR text and describe its format-7 instance.
   Checked: Dune build at format 7 (CLJR) in a private root copy; scratch compiles at formats 75 and 0 on the R210
   image.  No Admitted / Axiom; end theorems assume only the Rocq primitives and Classical_Prop.classic. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
Import ListNotations.
Open Scope Z_scope.

(* a contract with its integer argument list replaced; the flags-generalised contracts are set_a (a3 fl) S *)
Definition set_a {Args} (g : Args -> list Z) (S : scontract Args) : scontract Args :=
  SC (sc_stk S) g (sc_fp S) (sc_pre S) (sc_ret S) (sc_exit S).
Definition a3 (fl : Z) (a : Z * Z * Z * Z) : list Z := let '(c, f, _, _) := a in [c; f; fl].
