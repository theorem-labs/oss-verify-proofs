(*                    names pointed at the Orig/ twins by my                        ; no image number stands in a kept line, so the mover did not run; what is cut is said in the comment after the reloc line *)
(* reloc14 58b423bf8c6475186874473341a7feb1 *)
(*        (                ),            (G2, the ASan ORIGINAL image): Orig/ CUT EDITION r0, A TRIAL, of          's
   DUA/Sp/A_armexitA          (ASan arms kit, r0             the arm EXIT, dsl_step's shared epilogue on the dsl
   ASan image). The original inlines dsl_step in target_run: it has no such epilogue, and the text has no Orig/
   twin. Other kit texts still take three lemmas from it that name no code (      's note walk A_vnvA). KEPT
   VERBATIM: [RETIRED_MAGIC] and the lemmas [outside_decA], [rw_cells_agreeA], [cells_someA]. CUT, in two ranges
   marked where they stood: the two code points of the epilogue, and the whole Section of the exit walk. No kept
   line is changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a Callee6a CalleeSF6a AsanSetShF6a FrameA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_entryA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* Orig/ cut edition: TWO DEFINITIONS STOOD HERE (the patched text's lines 30 and 31): two code points of
   dsl_step's epilogue *)
Definition RETIRED_MAGIC : Z := 1172321806.                          (** [a1115], kRetiredStackFrameMagic *)

(** an address is in a write set or outside it *)
Lemma outside_decA : forall W x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; cbn [outside]; [left; exact I|].
  destruct (IH x) as [O|(l & h & IN & R)].
  - destruct (Z.lt_ge_cases x lo); [left; split; [lia| exact O]|].
    destruct (Z.lt_ge_cases x hi); [right; exists lo, hi; split; [left; reflexivity| lia]| left; split; [lia| exact O]].
  - right. exists l, h. split; [right; exact IN| exact R].
Qed.

(** cells whose bytes a step left alone are still cells (A_hsiteA's copy, which this file does not import) *)
Lemma rw_cells_agreeA : forall (m m' : word -> option byte) A cs, rw_cells psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> m' (Mem.wa a) = m (Mem.wa a)) -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))) by (apply EQ; lia).
    specialize (WW i Hi). unfold wview in *. rewrite E. exact WW.
Qed.

(** a cell past the image is a mapped byte (its read does not fall back to the image) *)
Lemma cells_someA : forall (m : word -> option byte) A cs, rw_cells psegs m A cs -> AddrA.img_hi <= A ->
  forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m x <> None.
Proof.
  intros m A cs [[Hwf (H0 & H1 & HB)] _] HA x Hx. pose proof (cells_bytes_length cs Hwf) as CL.
  pose proof (bv_unsigned_in_range 64 x) as XR.
  set (i := Z.to_nat (bv_unsigned x - A)).
  assert (Hi : (i < length (cells_bytes cs))%nat) by (subst i; rewrite CL; lia).
  pose proof (HB i Hi) as E.
  assert (Ex : Mem.wa (A + Z.of_nat i) = x).
  { apply bv_eq. rewrite Mem.wa_unsigned by (subst i; lia). subst i. rewrite Z2Nat.id by lia. lia. }
  rewrite Ex in E. rewrite ref_mrd_overlay in E by lia.
  destruct (nth_error (cells_bytes cs) i) eqn:EN; [| apply nth_error_None in EN; lia].
  rewrite E. discriminate.
Qed.

(* Orig/ cut edition: THE SECTION OF THE EXIT WALK STOOD HERE (the patched text's lines 73 to 214): the walk of
   dsl_step's shared epilogue and its two Section hypotheses. The original has no such code *)
