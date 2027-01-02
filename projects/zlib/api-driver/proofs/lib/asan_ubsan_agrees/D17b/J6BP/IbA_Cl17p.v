(* ZIB_P, IbA_Cl17p (mmap-port): the P twin of              (       ): CODELENS's loop over the relation (cl_loop),
   against back_codelens (iterZ over lift codelens_body, in() having nothing left): trips while have < nlen + ndist
   (each raises have: IbA_ClM2p), then the loop's end at +0x560 (cle), the dispatch with BAD (a repeat refused; a0 =
   mode), or inf_leave (in() refusing). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InfBackClinv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbA_Cl1p IbA_Cl2p IbA_ClMp IbA_ClM2p
  IbA_Cl9p IbA_Cl16p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** back_codelens's trip *)
Definition cl_step (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst)
  : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst + @bres ZArmsGen.ib_inst ZArmsGen.ib_outst unit :=
  let s := w_s (b_w b) in
  if is_have s <? is_nlen s + is_ndist s then
    match lift ZArmsGen.ib_in codelens_body b with
    | BOk _ true b' => inl b'
    | BOk _ false b' => inr (BOk unit tt b')
    | BOut _ b' => inr (BOut unit b')
    end
  else inr (BOk unit tt b).

Lemma back_codelens_eq : forall b,
  back_codelens ZArmsGen.ib_in b = iterZ 321 cl_step (fun b => BOk unit tt b) b.
Proof. reflexivity. Qed.

Section ClLoop.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma cl_loop : forall (k : nat) (F : Z) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle v bx I0 R M ->
    is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) - is_have (w_s (b_w bx)) <= Z.of_nat k -> Z.of_nat k < F ->
    exists R' M' pc',
      msteps DPImg.psegs
        (mkst R (zw (if is_have (w_s (b_w bx)) <? is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) then cl_H else cl_X))
              M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_mframe v M M'
      /\ match iterZ F cl_step (fun b => BOk unit tt b) bx with
         | BOk _ _ b' =>
             (pc' = cl_X /\ (exists I1, cle v b' I1 R' M')
              /\ is_nlen (w_s (b_w b')) + is_ndist (w_s (b_w b')) <= is_have (w_s (b_w b')))
             \/ (pc' = pcb_disp /\ (exists I1, IBMEM v b' I1 M') /\ IBFIX v R' /\ IBVARS v (b_w b') R'
                 /\ getr R' 10 = zw (is_mode (w_s (b_w b'))) /\ is_mode (w_s (b_w b')) = BAD)
         | BOut _ b' => ib_arm_post v (BOut unit b') M R' M' pc'
         end.
  Proof.
    induction k as [|k IH]; intros F bx I0 R M HE Hk HF.
    - (* no trip left: have >= nlen + ndist *)
      rewrite iterZ_step by lia. unfold cl_step at 1.
      rewrite (proj2 (Z.ltb_ge _ _)) by lia.
      exists R, M, cl_X. split; [unfold cl_X; apply mst_refl|]. split; [apply ib_mframe_refl|].
      left. split; [reflexivity|]. split; [exists I0; exact HE | lia].
    - rewrite iterZ_step by lia. unfold cl_step at 1.
      destruct (Z.ltb_spec (is_have (w_s (b_w bx))) (is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)))) as [Hlt|Hge].
      2:{ exists R, M, cl_X. split; [unfold cl_X; apply mst_refl|]. split; [apply ib_mframe_refl|].
          left. split; [reflexivity|]. split; [exists I0; exact HE | lia]. }
      pose proof HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI & _ & Hn & _).
      pose proof HI as (Hnl & Hnd & Hhv & _).
      pose proof (cl_trip v C bx I0 R M HE Hlt) as T.
      destruct (codelens_body (b_w bx)) as [[|] w' | wl | rc w'] eqn:EB; [| | | destruct T].
      + (* a trip that goes on *)
        rewrite (lift_run codelens_body bx true w' EB).
        destruct T as (R1 & M1 & pc1 & MS1 & MF1 & Epc & HE1).
        destruct (codelens_body_have (b_w bx) w' ltac:(lia) ltac:(lia) EB) as (Hup & Enl & End).
        pose proof HE1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI1 & _).
        destruct (IH (F - 1) (bset_w bx w') I0 R1 M1 HE1 ltac:(cbn [b_w bset_w]; rewrite Enl, End; lia)
                    ltac:(lia))
          as (R2 & M2 & pc2 & MS2 & MF2 & POST).
        cbn [b_w bset_w] in MS2.
        exists R2, M2, pc2. split; [rewrite Epc in MS1; exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
        revert POST. destruct (iterZ (F - 1) cl_step (fun b => BOk unit tt b) (bset_w bx w')) as [u b' | b'];
          intros POST; [exact POST|].
        unfold ib_arm_post in POST |- *. destruct POST as (MF3 & POST).
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF3) | exact POST].
      + (* a repeat refused: BAD *)
        rewrite (lift_run codelens_body bx false w' EB).
        destruct T as (R1 & M1 & MS1 & MF1 & HM1 & HF1 & HV1 & G11).
        exists R1, M1, pcb_disp. split; [exact MS1|]. split; [exact MF1|].
        right. split; [reflexivity|]. split; [exists I0; exact HM1|]. split; [exact HF1|]. split; [exact HV1|].
        split; [exact G11 | exact (codelens_body_false (b_w bx) w' EB)].
      + (* in() refusing *)
        rewrite (lift_null codelens_body bx wl EB Hn), (ib_in_fst_nil (b_i bx) Hn).
        destruct T as (R1 & M1 & MS1 & POST).
        exists R1, M1, pcb_leave. split; [exact MS1 | ].
        unfold ib_arm_post in POST |- *. destruct POST as (MF1 & POST). split; [exact MF1 | split; [exact MF1 | exact POST]].
  Qed.
End ClLoop.
