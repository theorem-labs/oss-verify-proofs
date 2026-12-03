(* ZIB_P, P-TOP (g-residue): the P twin of             (       ). The whole call on the plain image: the entry
   (IbEntry2p) and the loop with inf_leave (IbBody6p), against InfBack.inflateBack_m (InfBackStart.inflateBack_m_start),
   from f_inflateBack to the return, with the registers and the memory facts the statement's post is built from.
   LEN's and TABLE's arms are Section hypotheses (IbLoop6p). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateInv
  InfBackMu InfBackX InfBackO InfBackStart InfBackFuelInst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbArmL6p IbA_Stored4p IbLeaveF6p IbLoop6p
  IbBody6p IbEntry2p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section Main.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis MEMCPY : memcpy_run6p.
  Hypothesis WN32 : bc_WN v = 32768.
  Hypothesis XINV : back_step_xinv_stmt.
  Hypothesis XOUT : back_step_oinv_stmt.
  Hypothesis LEN_ARM : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = LEN ->
    bk_finv b -> bk_xinv b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm LEN)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_post v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.
  Hypothesis TAB_STEP : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_postL v (back_step ZArmsGen.ib_in ZArmsGen.ib_out b) M R' M' pc'.

  Theorem ib_main : forall (M : word -> option byte) (ist : inflate_state) (win : arr) (in_null : bool)
                           (bytes : list Z) (ic : ZArmsGen.ib_inst) (oc : ZArmsGen.ib_outst),
    getr (bc_R0 v) 2 = zw (bc_sp v) -> getr (bc_R0 v) 10 = zw (bc_ZP v) -> getr (bc_R0 v) 11 = zw AddrP.f_ib_in ->
    getr (bc_R0 v) 12 = zw (bc_CP v) -> getr (bc_R0 v) 13 = zw AddrP.f_ib_out -> getr (bc_R0 v) 14 = zw (bc_CP v) ->
    (in_null = true <-> bc_NIN v = 0) -> bc_NN v = zlength bytes -> bc_INN v = zlength (snd ic) ->
    ib_start_ok ist win in_null bytes ic oc -> ib_callmem v M ist win bytes ic oc ->
    let res := inflateBack_m ZArmsGen.ib_in ZArmsGen.ib_out ist win in_null bytes ic oc
                 (zlength bytes + (if fst ic then 0 else zlength (snd ic))) in
    exists R' M' Mp b' I1,
      msteps DPImg.psegs (mkst (bc_R0 v) (zw pcb_ib) M s6p_rom) (mkst R' (getr (bc_R0 v) 1) M' s6p_rom)
      /\ getr R' 10 = zw (ibr_rc res) /\ getr R' 2 = zw (bc_sp v) /\ ibsaved_ok v R'
      /\ getr R' 3 = getr (bc_R0 v) 3 /\ getr R' 4 = getr (bc_R0 v) 4
      /\ ib_mframe v M Mp /\ IBMEM v b' I1 Mp /\ bk_oinv b'
      /\ back_loop ZArmsGen.ib_in ZArmsGen.ib_out (16 * (zlength bytes + (if fst ic then 0 else zlength (snd ic)) + 16))
           (ib_start ist win in_null bytes ic oc) = b'
      /\ is_window (w_s (b_w b')) = ibr_win res /\ b_i b' = ibr_ins res
      /\ cell DPImg.psegs M' (bc_CP v + 16) 8 (ZArmsGen.ibo_total (ibr_outs res))
      /\ cell DPImg.psegs M' (bc_CP v + 24) 8 (ZArmsGen.ibo_calls (ibr_outs res))
      /\ cell DPImg.psegs M' (bc_CP v + 32) 4 (ZArmsGen.ibo_stopped (ibr_outs res))
      /\ cell DPImg.psegs M' (bc_CP v + 40) 8 (ZArmsGen.ibo_h (ibr_outs res))
      /\ (forall x : word, ~ (bc_CP v + 16 <= bv_unsigned x < bc_CP v + 36) ->
            ~ (bc_CP v + 40 <= bv_unsigned x < bc_CP v + 48) -> ~ (bc_ZP v <= bv_unsigned x < bc_ZP v + 12) ->
            M' x = Mp x).
  Proof.
    intros M ist win in_null bytes ic oc H2 H10 H11 H12 H13 H14 HN HNN HINN SO CM res.
    destruct (ib_entry v C M ist win in_null bytes ic oc H2 H10 H11 H12 H13 H14 HN HNN HINN WN32 SO CM)
      as (R1 & M1 & MS1 & HI & AG1 & GR1).
    set (inn := zlength bytes + (if fst ic then 0 else zlength (snd ic))) in *.
    pose proof (start_mu ist win in_null bytes ic oc SO) as Hmu.
    assert (Hinn : 0 <= inn).
    { unfold inn. pose proof (zlength_nonneg bytes). pose proof (zlength_nonneg (snd ic)). destruct (fst ic); lia. }
    pose proof (start_finv ist win in_null bytes ic oc SO) as F0.
    destruct (ib_body v C MEMCPY WN32 XINV XOUT LEN_ARM TAB_STEP (Z.to_nat (16 * inn + 2)) (16 * (inn + 16))
                (ib_start ist win in_null bytes ic oc) (bc_NIN v) R1 M1 HI ltac:(rewrite Hmu; fold inn; lia)
                ltac:(lia))
      as (R' & M' & Mp & b' & I1 & MS2 & EL & MF & HM' & O' & R10 & R2 & SV & G3 & G4 & Ct & Cc & Cs & Ch & AG2).
    assert (Hm0 : is_mode (w_s (b_w (ib_start ist win in_null bytes ic oc))) = TYPE) by reflexivity.
    rewrite Hm0 in MS2.
    assert (ER : res = (let b := back_leave ZArmsGen.ib_out b' in let w := b_w b in
                        mkIBR (iset_self_blk (w_s w) (is_self_blk ist)) (is_window (w_s w)) (b_i b) (b_o b)
                              (ir_ret (w_r w)))).
    { unfold res. rewrite inflateBack_m_start. fold inn. rewrite EL. reflexivity. }
    exists R', M', Mp, b', I1.
    split; [exact (msteps_trans DPImg.psegs _ _ _ MS1 MS2)|].
    rewrite ER. cbv zeta. cbn [ibr_rc ibr_win ibr_ins ibr_outs].
    split; [exact R10|]. split; [exact R2|]. split; [exact SV|]. split; [exact G3|]. split; [exact G4|].
    split.
    { (* the entry's few stores lie where an arm may write *)
      destruct MF as (G2 & A2). split; [intros x Hx; apply G2, GR1, Hx|].
      intros x X1 X2 X3 X4 X5. rewrite (A2 x X1 X2 X3 X4 X5). apply AG1; intros Hin.
      - apply X1. unfold IB_FRAME in *. lia.
      - apply X3. lia.
      - apply X2. lia.
      - apply X2. lia. }
    split; [exact HM'|]. split; [exact O'|]. split; [exact EL|].
    split; [unfold back_leave; destruct (_ <? _); [destruct (ZArmsGen.ib_out _ _); reflexivity | reflexivity]|].
    split; [unfold back_leave; destruct (_ <? _); [destruct (ZArmsGen.ib_out _ _); reflexivity | reflexivity]|].
    split; [exact Ct|]. split; [exact Cc|]. split; [exact Cs|]. split; [exact Ch | exact AG2].
  Qed.

  (* the z_stream's state / hooks / opaque (ZP+56..88) and the ctx's pad (CP+36..40) lie outside every region
     ib_mframe lets the call write (          's E4 ask (b),       ) *)
  Lemma ib_mframe_keep : forall M Mp : word -> option byte, ib_mframe v M Mp ->
    forall x : word, bc_ZP v + 56 <= bv_unsigned x < bc_ZP v + 88 \/ bc_CP v + 36 <= bv_unsigned x < bc_CP v + 40 ->
      Mp x = M x.
  Proof.
    intros M Mp (_ & A) x Hx. pose proof C as C'.
    destruct C' as [_ Csp CZ CS CC' CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ
                    DNS DNC DNW Sb].
    destruct Hx as [Hx|Hx]; apply A; intros H.
    - clear - Hx H DfZ. lia.
    - clear - Hx H DZS. lia.
    - clear - Hx H. lia.
    - clear - Hx H DZC. lia.
    - clear - Hx H DZW. lia.
    - clear - Hx H DfC. lia.
    - clear - Hx H DSC. lia.
    - clear - Hx H DZC. lia.
    - clear - Hx H. lia.
    - clear - Hx H DCW. lia.
  Qed.
End Main.
