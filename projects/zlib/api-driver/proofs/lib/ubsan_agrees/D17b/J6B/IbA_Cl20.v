(* E24b, IbA_Cl20 (       ): TABLE's whole arm (tab_arm), against back_TABLE: the header (IbA_Tab16), CODELENS'
   entry and loop (IbA_Cl7 / IbA_Cl17), then the tables (IbA_Cl18 / IbA_Cl19). Every end is an arm's end
   (ib_arm_post), or LEN's arm entered at 0xa24 when both tables are built (ib_arm_postL). in() has nothing left to
   give at TABLE (the loop's invariant), so no step reruns on a refill. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateArms InfBack InflateInv InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import InflRod6 InflCtx6 Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6B Require Import IbCtx6 IbLib6 IbPull6 IbMem6 IbMem8 IbA_Stored4 IbA_Tab8
  IbA_Tab9 IbA_Tab11 IbA_Tab16 IbA_Cl1 IbA_Cl7 IbA_Cl9 IbA_Cl17 IbA_ClM3 IbA_Cl18 IbA_Cl19.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

(** a lift that answered with in() exhausted: the helper ran on the state as it was *)
Lemma lift_ok_inv : forall {A : Type} (a : AM A) (b b1 : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) (x : A),
  lift ZArmsGen.ib_in a b = BOk A x b1 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
  a (b_w b) = ARun x (b_w b1) /\ b1 = bset_w b (b_w b1).
Proof.
  intros A a b b1 x E Hn. destruct (a (b_w b)) as [y w1 | wl | rc w1] eqn:EB.
  - rewrite (lift_run a b y w1 EB) in E. injection E as <- <-. split; reflexivity.
  - rewrite (lift_null a b wl EB Hn) in E. discriminate E.
  - (* E goes back into the goal first: a cbn of lift_k on the literal 64 unfolds all 64 levels *)
    revert E. unfold lift. destruct (64%nat) as [|k] eqn:E64; [discriminate|]. cbn [lift_k]. rewrite EB.
    intros E. discriminate E.
Qed.

(** after a refused repeat (mode BAD) the tables are skipped *)
Lemma tables_atbad : forall w, is_mode (w_s w) = BAD -> back_tables_am w = ARun tt w.
Proof. intros w Hm. unfold back_tables_am. cbv beta iota delta [abind gs]. rewrite Hm. reflexivity. Qed.

Section TabArm.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6.

  (** an arm's end, or LEN's arm entered directly (TABLE falls into LEN, not through the dispatch) *)
  Definition ib_arm_postL {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_arm_post v res M R' M' pc'
    \/ (pc' = pcb_arm LEN /\ ib_mframe v M M'
        /\ match res with
           | BOk _ _ b' => (exists I0', IBMEM v b' I0' M') /\ IBFIX v R' /\ IBVARS v (b_w b') R'
                           /\ is_mode (w_s (b_w b')) = LEN
           | BOut _ _ => False
           end).

  Lemma tab_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', msteps s6u_segs (mkst R (zw (pcb_arm TABLE)) M s6u_rom) (mkst R' (zw pc') M' s6u_rom)
      /\ ib_arm_postL (back_TABLE ZArmsGen.ib_in b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm Hb Hh HS Hcs Hn.
    destruct (tab_hdr v C ITABLE b I0 R M HM HF HV Hm Hb Hh HS Hcs) as (R1 & M1 & pc1 & MS1 & TP).
    pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSz & _).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Marr].
    destruct Marr as (L1 & L2 & L3 & _ & _ & _ & B1 & B2 & B3 & _ & _).
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ OS _ NI _ _ _ _ _ _].
    destruct CS as (CS1 & CS2 & CS3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    cbv beta delta [back_TABLE bbind].
    revert TP. destruct (lift ZArmsGen.ib_in back_table_am b) as [ok b1 | b1] eqn:EL; intros TP.
    2:{ (* in() refused in the header *)
        exists R1, M1, pc1. split; [exact MS1|]. left.
        first [ exact TP | cbv beta iota delta [tab_post ib_arm_post] in TP |- *; exact TP ]. }
    destruct ok.
    2:{ (* the header refused (BAD) *)
        exists R1, M1, pc1. split; [exact MS1|]. left.
        first [ exact TP | cbv beta iota delta [tab_post bret ib_arm_post] in TP |- *; exact TP ]. }
    cbv beta iota delta [tab_post] in TP. destruct TP as (-> & MF1 & I1 & CR).
    destruct (lift_ok_inv back_table_am b b1 true EL Hn) as (Hlt & Eb1).
    assert (Ei : b_i b1 = b_i b) by (rewrite Eb1; reflexivity).
    destruct (back_table_clinv (b_w b) (b_w b1) L1 L2 L3 ltac:(split; [exact B1 | split; [exact B2 | exact B3]]) Hlt)
      as (HI1 & _).
    unfold clr in CR. cbv zeta in CR.
    destruct CR as (HM1 & HF1 & TK & C128 & C132 & C136 & C140 & C104 & Elc & C120 & C144 & Hlb & Hnx & Hh0 & Hm1).
    pose proof TK as (T8 & T24 & T18 & T27 & T19 & Tb & Th & Ti).
    pose proof HF1 as (F2 & F26 & _).
    pose proof HI1 as (Hnl & Hnd & _).
    pose proof HM1 as HM1'. destruct HM1' as [Mrod1 _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ _ _ _ _ MmS1 _ _ _].
    assert (Hhv31 : 0 <= ir_have (w_r (b_w b1)) < 2 ^ 31).
    { split; [lia|]. destruct Hv1 as [H0|[Hr|Hr]]; [clear - H0 Hv0; lia | clear - Hr Hv0 NI3; lia | clear - Hr Hv0 CI3; lia]. }
    clear Hv1.
    (* CODELENS' entry: have = 0 *)
    destruct (cl_entry M1 R1 (bc_S v) (is_nlen (w_s (b_w b1))) (is_ndist (w_s (b_w b1))) (ir_have (w_r (b_w b1)))
                F26 T18 CS1 CS2 CS3 Hnl Hnd Hhv31 OS Mrod1 C132 C136 ltac:(intros y Hy; apply MmS1; lia))
      as (R2 & MSe & R2_10 & R2_12 & FR2).
    set (M2 := wbytes M1 (zw (bc_S v + 156)) (Z_to_le_bytes 4 0)) in *.
    assert (HE : cle v b1 I1 R2 M2).
    { unfold cle. cbv zeta.
      split; [subst M2; apply (ibmem_sfree v C b1 I1 M1); [exact HM1 | rewrite length_Z_to_le_bytes; lia]|].
      split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1|].
      split.
      { unfold IBVARS. cbv zeta.
        split; [rewrite (FR2 (8%bv : reg) eq_refl); exact T8|].
        split; [rewrite (FR2 (25%bv : reg) eq_refl); exact T24|].
        split; [exact R2_10|].
        split; [rewrite (FR2 (24%bv : reg) eq_refl); exact T27|].
        rewrite (FR2 (20%bv : reg) eq_refl); exact T19. }
      split; [exact Tb|]. split; [exact Th|]. split; [exact Ti|]. split; [exact R2_12|].
      split.
      { unfold clcells. subst M2.
        split; [apply cell_write_other; [exact C132 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [apply cell_write_other; [exact C136 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        split; [rewrite Hh0; apply cell_write_same; lia|].
        split; [apply cell_write_other; [exact C104 | ..]; rewrite ?length_Z_to_le_bytes; lia|].
        apply cell_write_other; [exact C120 | ..]; rewrite ?length_Z_to_le_bytes; lia. }
      split; [exact HI1|]. split; [exact Hm1|]. split; [rewrite Ei; exact Hn | rewrite Ei; exact HSz]. }
    (* the loop *)
    assert (Hk : is_nlen (w_s (b_w b1)) + is_ndist (w_s (b_w b1)) - is_have (w_s (b_w b1)) <= Z.of_nat 320%nat)
      by (change (Z.of_nat 320%nat) with 320; lia).
    destruct (cl_loop v C 320%nat 321 b1 I1 R2 M2 HE Hk ltac:(change (Z.of_nat 320%nat) with 320; lia))
      as (R3 & M3 & pc3 & MS3 & MF3 & POST).
    rewrite (proj2 (Z.ltb_lt _ _)) in MS3 by lia.
    assert (MF13 : ib_mframe v M M3).
    { eapply ib_mframe_trans; [exact MF1|]. eapply ib_mframe_trans; [| exact MF3].
      subst M2. apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
    assert (MS13 : msteps s6u_segs (mkst R (zw (pcb_arm TABLE)) M s6u_rom) (mkst R3 (zw pc3) M3 s6u_rom))
      by exact (msteps_trans s6u_segs _ _ _ MS1 (msteps_trans s6u_segs _ _ _ MSe MS3)).
    assert (Hcs3 : mapped M3 (bc_sp v - IB_FRAME - 4096) 4096) by (intros y Hy; apply (proj1 MF13), Hcs, Hy).
    cbv beta iota delta [bseq bbind]. rewrite back_codelens_eq.
    revert POST. destruct (iterZ 321 cl_step (fun b => BOk unit tt b) b1) as [u b2 | b2]; intros POST.
    2:{ (* in() refused in the loop *)
        exists R3, M3, pc3. split; [exact MS13|]. left.
        unfold ib_arm_post in POST |- *. destruct POST as (_ & POST). split; [exact MF13 | exact POST]. }
    destruct POST as [(-> & (I2 & HE2) & Hge) | (-> & (I2 & HM2) & HF2 & HV2 & G11 & Hbad)].
    - (* the loop's end: the tables *)
      destruct (cl_tab_l v C ITABLE b2 I2 R3 M3 HE2 Hge Hcs3) as (R4 & M4 & pc4 & MS4 & MF4 & POST4).
      assert (Hcs4 : mapped M4 (bc_sp v - IB_FRAME - 4096) 4096) by (intros y Hy; apply (proj1 MF4), Hcs3, Hy).
      destruct POST4 as [(-> & w' & HT & HM4 & HF4 & HV4 & G4) | (-> & He1 & Hr0 & HL)].
      + (* missing end-of-block, or the lengths table refused *)
        exists R4, M4, pcb_disp. split; [exact (msteps_trans s6u_segs _ _ _ MS13 MS4)|].
        rewrite (lift_run back_tables_am b2 tt w' HT). left.
        split; [exact (ib_mframe_trans v _ _ _ MF13 MF4)|].
        split; [reflexivity|]. split; [exists I2; exact HM4|]. split; [exact HF4|]. split; [exact HV4 | exact G4].
      + destruct (cl_tab_d v C ITABLE b2 I2 R4 M4 HL Hr0 He1 Hcs4)
          as (R5 & M5 & pc5 & MS5 & MF5 & w' & HT & HM5 & HF5 & HV5 & [(-> & G5) | (-> & Hlen)]).
        * (* the distances table refused *)
          exists R5, M5, pcb_disp.
          split; [exact (msteps_trans s6u_segs _ _ _ MS13 (msteps_trans s6u_segs _ _ _ MS4 MS5))|].
          rewrite (lift_run back_tables_am b2 tt w' HT). left.
          split; [exact (ib_mframe_trans v _ _ _ MF13 (ib_mframe_trans v _ _ _ MF4 MF5))|].
          split; [reflexivity|]. split; [exists I2; exact HM5|]. split; [exact HF5|]. split; [exact HV5 | exact G5].
        * (* both tables built: LEN's arm *)
          exists R5, M5, (pcb_arm LEN).
          split; [exact (msteps_trans s6u_segs _ _ _ MS13 (msteps_trans s6u_segs _ _ _ MS4 MS5))|].
          rewrite (lift_run back_tables_am b2 tt w' HT). right.
          split; [reflexivity|].
          split; [exact (ib_mframe_trans v _ _ _ MF13 (ib_mframe_trans v _ _ _ MF4 MF5))|].
          split; [exists I2; exact HM5|]. split; [exact HF5|]. split; [exact HV5 | exact Hlen].
    - (* a repeat refused: BAD, the tables skipped *)
      exists R3, M3, pcb_disp. split; [exact MS13|].
      rewrite (lift_run back_tables_am b2 tt (b_w b2) (tables_atbad (b_w b2) Hbad)), bset_w_self. left.
      split; [exact MF13|]. split; [reflexivity|]. split; [exists I2; exact HM2|]. split; [exact HF2|].
      split; [exact HV2 | exact G11].
  Qed.
End TabArm.
