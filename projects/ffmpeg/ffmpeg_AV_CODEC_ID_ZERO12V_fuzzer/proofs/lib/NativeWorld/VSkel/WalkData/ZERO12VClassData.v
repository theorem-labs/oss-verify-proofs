(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Harness/Structure/WalkData/Aura2ClassData.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
(* ZERO12V class branch data only; no truth lemma or class proof. Evidence tooling. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l YP06.
Import ListNotations. Open Scope Z_scope.
Definition le32sv (k : Z) (top : sv -> sv) : sv :=
  SExt true 32 (SAlu ALU_OR (SAlu ALU_OR (SAlu ALU_SLL (top (SData 1 (k + 3) 1)) (SLit 24)) (SAlu ALU_SLL (SData 1 (k + 2) 1) (SLit 16)))
                  (SAlu ALU_OR (SAlu ALU_SLL (SData 1 (k + 1) 1) (SLit 8)) (SData 1 k 1))).
Definition TW : sv := Eval vm_compute in le32sv 0 (SExt true 8).
Definition TH : sv := Eval vm_compute in le32sv 4 (fun x => x).
Definition W0 : sv := SAlu ALU_ADD TW (SLit 0).
Definition H0 : sv := SAlu ALU_ADD TH (SLit 0).
(* the harness check (av_image_check_size, 0x9cd50): stride = (w << 32) >> 29 *)
Definition STRIDE : sv := SAlu ALU_SRL (SAlu ALU_SLL W0 (SLit 32)) (SLit 29).
Definition PROD : sv :=
  SMd M_MUL (SAlu ALU_ADD STRIDE (SLit 1024)) (SAlu ALU_SRL (SAlu ALU_SLL (SAlu ALU_ADD H0 (SLit 128)) (SLit 32)) (SLit 32)).
(* its four branches all pass: blez w, blez h not taken; blt (2^31 - 1026) stride not taken; bltu prod (2^31 - 1) taken *)
Definition CF_CHECK : list acond :=
  [mkAC (neg_bc BC_GE) (SLit 0) W0; mkAC (neg_bc BC_GE) (SLit 0) H0;
   mkAC (neg_bc BC_LT) (SLit 2147482622) STRIDE; mkAC BC_LTU PROD (SLit 2147483647)].

(* avcodec_open2 tests the dimensions against 0 before ff_set_dimensions (bne w, bne h: taken) *)
Definition CF_NZ : list acond := [mkAC BC_NE TW (SLit 0); mkAC BC_NE TH (SLit 0)].
(* ff_set_dimensions -> av_image_check_size2 (0x9ce08) with max_pixels = 2^24: the same four checks pass (operands
   carry extra "+ 0" wrappers from the argument moves), then max_pixels >= h * (uint32) w fails (bge not taken) *)
Definition W2 : sv := SAlu ALU_ADD W0 (SLit 0).
Definition H3 : sv := SAlu ALU_ADD (SAlu ALU_ADD H0 (SLit 0)) (SLit 0).
Definition STRIDE2 : sv := SAlu ALU_SRL (SAlu ALU_SLL W2 (SLit 32)) (SLit 29).
Definition PROD2 : sv := SMd M_MUL (SAlu ALU_ADD STRIDE2 (SLit 1024)) (SAlu ALU_ADD H3 (SLit 128)).
Definition PIX : sv := SMd M_MUL H3 (SAlu ALU_SRL (SAlu ALU_SLL W2 (SLit 32)) (SLit 32)).
Definition CF_CHECK2 : list acond :=
  [mkAC (neg_bc BC_GE) (SLit 0) W2; mkAC (neg_bc BC_GE) (SLit 0) H3;
   mkAC (neg_bc BC_LT) (SLit 2147482622) STRIDE2; mkAC BC_LTU PROD2 (SLit 2147483647)].
Definition CF_MAXPIX : list acond := [mkAC (neg_bc BC_GE) (SLit 16777216) PIX].

Definition CF_OPEN_FAILS : list acond := CF_CHECK ++ CF_NZ ++ CF_CHECK2 ++ CF_MAXPIX.
Definition TBPCS : sv := Eval vm_compute in le32sv 16 (fun x => x).
Definition CF_BPCS_NEG : list acond := [mkAC BC_LT TBPCS (SLit 0)].
