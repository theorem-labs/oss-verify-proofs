(*         (ASan arm 26 [checksum], r0           ;          ): arm 26's model on ASan (ZArmsGen.op_checksum at
   zlib_targetDA's instance: PStateA, amallocD RESV, afreeD, the stdout lens psa_so) in named pieces, as        's
   A22_modelA: zget ;; the scratch test ;; [s26A_bodyM] (the stage, the bounded cut, then [s26A_tailM]: the three
   notes and DSL_OK). The checksum values are named functions of the staged bytes and the cut ([ck26_*]).
   [op_checksumA_split] is the definitional unfolding (reflexivity), so the pieces are ZArmsGen's text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD DslZlibD ZHooksD ZArmsD ZArmsGen.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ZMDA := (MD PStateA aptrA zt zobj).

(** the eighteen calls' values: the whole input, its two parts at the cut, and the combinations *)
Definition ck26_a (inb : list Z) : Z := adler32_m (adler32_m 0 None) (Some inb).
Definition ck26_c (inb : list Z) : Z := crc32_m (crc32_m 0 None) (Some inb).
Definition ck26_a1 (inb : list Z) (cut : Z) : Z := adler32_m (adler32_m 0 None) (Some (zfirstn cut inb)).
Definition ck26_a2 (inb : list Z) (cut : Z) : Z := adler32_m (adler32_m 0 None) (Some (zskipn cut inb)).
Definition ck26_c1 (inb : list Z) (cut : Z) : Z := crc32_m (crc32_m 0 None) (Some (zfirstn cut inb)).
Definition ck26_c2 (inb : list Z) (cut : Z) : Z := crc32_m (crc32_m 0 None) (Some (zskipn cut inb)).
Definition ck26_ac (inb : list Z) (cut : Z) : Z :=
  adler32_combine_m (ck26_a1 inb cut) (ck26_a2 inb cut) (Z.of_N (lengthN inb) - cut).
Definition ck26_cc (inb : list Z) (cut : Z) : Z :=
  crc32_combine_m (ck26_c1 inb cut) (ck26_c2 inb cut) (Z.of_N (lengthN inb) - cut).
Definition ck26_gen (inb : list Z) (cut : Z) : Z := crc32_combine_gen_m (Z.of_N (lengthN inb) - cut).
Definition ck26_cg (inb : list Z) (cut : Z) : Z :=
  crc32_combine_op_m (ck26_c1 inb cut) (ck26_c2 inb cut) (ck26_gen inb cut).
Definition ck26_agree (inb : list Z) (cut : Z) : bool :=
  ((ck26_a inb =? ck26_a inb) && (ck26_c inb =? ck26_c inb) && (ck26_a inb =? ck26_ac inb cut)
   && (ck26_c inb =? ck26_cc inb cut) && (ck26_c inb =? ck26_cg inb cut))%bool.

(** the three notes' lines *)
Definition s26A_line1 (inb : list Z) (cut : Z) : list Z :=
  s"checksum n=" ++ udecZ (Z.of_N (lengthN inb)) ++ s" cut=" ++ udecZ cut ++ s" adler=" ++ hex8 (ck26_a inb)
  ++ s" crc=" ++ hex8 (ck26_c inb) ++ s" agree=" ++ sdecZ (if ck26_agree inb cut then 1 else 0) ++ nl.
Definition s26A_line2 (inb : list Z) (cut : Z) : list Z :=
  s"  adler_z=" ++ hex8 (ck26_a inb) ++ s" a1=" ++ hex8 (ck26_a1 inb cut) ++ s" a2=" ++ hex8 (ck26_a2 inb cut)
  ++ s" comb=" ++ hex8 (ck26_ac inb cut) ++ nl.
Definition s26A_line3 (inb : list Z) (cut : Z) : list Z :=
  s"  crc_z=" ++ hex8 (ck26_c inb) ++ s" c1=" ++ hex8 (ck26_c1 inb cut) ++ s" c2=" ++ hex8 (ck26_c2 inb cut)
  ++ s" comb=" ++ hex8 (ck26_cc inb cut) ++ s" gen=" ++ hex8 (ck26_gen inb cut) ++ s" op=" ++ hex8 (ck26_cg inb cut)
  ++ nl.

Section S26MA.
  Context {rcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).

  (** after the cut: the three notes and the result *)
  Definition s26A_tailM (inb : list Z) (ct : N) : ZMDA Z :=
    znote (ptr:=aptrA) psa_so set_so_psa (s26A_line1 inb (Z.of_N ct)) ;;;
    znote (ptr:=aptrA) psa_so set_so_psa (s26A_line2 inb (Z.of_N ct)) ;;;
    znote (ptr:=aptrA) psa_so set_so_psa (s26A_line3 inb (Z.of_N ct)) ;;;
    ret DSL_OK.

  (** the body after the scratch test: the stage, the cut, the tail *)
  Definition s26A_bodyM : ZMDA Z :=
    inb <- stageD (St:=PStateA) (ptr:=aptrA) SC_IN K_RAW ;;
    ct <- DslPrimD.dsl_bounded Lz (lengthN inb) ;;
    s26A_tailM inb ct.

  Lemma op_checksumA_split :
    @ZArmsGen.op_checksum PStateA aptrA psa_so set_so_psa =
    (t <- @tget PStateA aptrA zt zobj ;;
     if negb (zt_in_ok t) then ret DSL_SKIP else s26A_bodyM).
  Proof.
    unfold s26A_bodyM, s26A_tailM, s26A_line1, s26A_line2, s26A_line3, ck26_agree, ck26_cg, ck26_gen, ck26_cc, ck26_ac,
      ck26_c2, ck26_c1, ck26_a2, ck26_a1, ck26_c, ck26_a.
    reflexivity.
  Qed.
End S26MA.
