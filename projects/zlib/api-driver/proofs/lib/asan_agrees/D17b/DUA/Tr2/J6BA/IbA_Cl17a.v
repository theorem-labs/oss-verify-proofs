(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 CODELENS's loop over the relation
   (cl_loop), against back_codelens (iterZ over lift codelens_body, in() having nothing left): trips while have <
   nlen + ndist (each raises have: IbA_ClM2a), then the loop's end cl_E (cle), the dispatch with BAD (a repeat refused),
   or inf_leave (in() refusing; leave_postS).
   zlib 1.4 (                       ): the BAD end also states left's cell 392 (IbA_Cl16a.cl_trip's). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms InfBack InflateGarbBase InflateInv InflateInvTab InflateInvDec InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbMem6a IbPull6a IbIn6a IbA_Tab0a IbA_Tab1a IbA_Tab3a IbA_Tab6a IbA_Tab9a IbA_Tab11a IbA_Tab13a IbA_Tab16a IbA_Cl2a IbA_ClMa IbA_ClM2a IbA_Cl9a IbA_Cl16a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** back_codelens's trip (J6BP/IbA_Cl17p) *)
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

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section ClLoop.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Variable RNG : footprint.
  Hypothesis FP : IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> ib_mframe v M M' -> HP M'.

  Lemma cl_loop : forall (k : nat) (F : Z) (bx : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    cle v HP bx I0 R M ->
    (* zlib 1.4: s8 = &codes holds whenever the loop is at its end (                       ) *)
    (is_have (w_s (b_w bx)) < is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) \/ getr R 24 = zw (bc_S v + 1384)) ->
    is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) - is_have (w_s (b_w bx)) <= Z.of_nat k -> Z.of_nat k < F ->
    exists R' M' pc',
      mstepsF s6a_segs RNG
        (mkst R (zw (if is_have (w_s (b_w bx)) <? is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)) then tab_L else cl_E))
              M s6a_rom) (mkst R' (zw pc') M' s6a_rom)
      /\ ib_mframe v M M'
      /\ match iterZ F cl_step (fun b => BOk unit tt b) bx with
         | BOk _ _ b' =>
             (pc' = cl_E /\ (exists I1, cle v HP b' I1 R' M') /\ getr R' 24 = zw (bc_S v + 1384)
              /\ is_nlen (w_s (b_w b')) + is_ndist (w_s (b_w b')) <= is_have (w_s (b_w b')))
             \/ (pc' = pcb_disp /\ (exists I1, IBMEM v b' I1 M') /\ HP M' /\ IBHEAD v (b_w b') R'
                 /\ IBVARS v (b_w b') R' /\ cell s6a_segs M' (fa_of (bc_sp v) + 392) 8 (ir_left (w_r (b_w b')))
                 /\ is_mode (w_s (b_w b')) = BAD)
         | BOut _ b' => pc' = pcb_leave /\ leave_postS v b' M R' M'
         end.
  Proof.
    fp_ctx v C RNG FP.
    induction k as [|k IH]; intros F bx I0 R M HE H24 Hk HF.
    - (* no trip left: have >= nlen + ndist *)
      rewrite iterZ_step by lia. unfold cl_step at 1.
      rewrite (proj2 (Z.ltb_ge _ _)) by lia.
      exists R, M, cl_E. split; [apply mstepsF_refl|]. split; [apply ib_mframe_refl|].
      left. split; [reflexivity|]. split; [exists I0; exact HE|].
      split; [destruct H24 as [Hl | G24]; [lia | exact G24] | lia].
    - rewrite iterZ_step by lia. unfold cl_step at 1.
      destruct (Z.ltb_spec (is_have (w_s (b_w bx))) (is_nlen (w_s (b_w bx)) + is_ndist (w_s (b_w bx)))) as [Hlt|Hge].
      2:{ exists R, M, cl_E. split; [apply mstepsF_refl|]. split; [apply ib_mframe_refl|].
          left. split; [reflexivity|]. split; [exists I0; exact HE|].
          split; [destruct H24 as [Hl | G24]; [lia | exact G24] | lia]. }
      pose proof HE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HI & _ & Hn & _).
      pose proof HI as (Hnl & Hnd & Hhv & _).
      pose proof (cl_trip v C RNG FP HP HP_mf bx I0 R M HE Hlt) as T.
      destruct (codelens_body (b_w bx)) as [[|] w' | wl | rc w'] eqn:EB; [| | | destruct T].
      + (* a trip that goes on *)
        rewrite (lift_run codelens_body bx true w' EB).
        destruct T as (R1 & M1 & pc1 & MS1 & MF1 & Epc & HE1 & G241).
        destruct (codelens_body_have (b_w bx) w' ltac:(lia) ltac:(lia) EB) as (Hup & Enl & End).
        destruct (IH (F - 1) (bset_w bx w') I0 R1 M1 HE1 (or_intror G241) ltac:(rewrite b_w_bset, Enl, End; lia) ltac:(lia))
          as (R2 & M2 & pc2 & MS2 & MF2 & POST).
        rewrite b_w_bset in MS2.
        exists R2, M2, pc2. split; [rewrite Epc in MS1; exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF2)|].
        revert POST. destruct (iterZ (F - 1) cl_step (fun b => BOk unit tt b) (bset_w bx w')) as [u b' | b'];
          intros POST; [exact POST|].
        destruct POST as (Epc2 & POST). split; [exact Epc2|].
        unfold leave_postS in POST |- *. destruct POST as (MF3 & POST).
        split; [exact (ib_mframe_trans v _ _ _ MF1 MF3) | exact POST].
      + (* a repeat refused: BAD *)
        rewrite (lift_run codelens_body bx false w' EB).
        destruct T as (R1 & M1 & MS1 & MF1 & HM1 & HP1 & HH1 & HV1 & CL1).
        exists R1, M1, pcb_disp. split; [exact MS1|]. split; [exact MF1|].
        right. split; [reflexivity|]. split; [exists I0; exact HM1|]. split; [exact HP1|].
        rewrite b_w_bset. split; [exact HH1|]. split; [exact HV1|].
        split; [exact CL1 | exact (codelens_body_false (b_w bx) w' EB)].
      + (* in() refusing *)
        rewrite (lift_null codelens_body bx wl EB Hn), (ib_in_fst_nil (b_i bx) Hn).
        destruct T as (R1 & M1 & MS1 & POST).
        exists R1, M1, pcb_leave. split; [exact MS1 | ].
        split; [unfold leave_postS in POST; exact (proj1 POST)|]. split; [reflexivity | exact POST].
  Qed.
End ClLoop.
End FXG.
