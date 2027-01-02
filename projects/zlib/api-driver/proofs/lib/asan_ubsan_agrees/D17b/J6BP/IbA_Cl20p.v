(* ZIB_P, IbA_Cl20p (mmap-port): the P twin of              (       ): TABLE's whole arm (tab_arm), against
   back_TABLE: the header (IbA_Tab16p), CODELENS' entry and loop (IbA_Cl7p / IbA_Cl17p), then the tables (IbA_Cl18p /
   IbA_Cl19p). Every end is an arm's end (ib_arm_post), or LEN's arm entered at +0x8ec when both tables are built
   (g-residue's framework IbArmL6p.ib_arm_postL, r3). in() has nothing left to give at TABLE (the loop's invariant),
   so no step reruns on a refill. P's CODELENS entry stores strm to FR + 0 (cl_ibmem_sp0,        's lemma). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateArms InfBack InflateInv InfBackClinv InfBackTabs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbRomL6p IbMem6p IbMem8p IbArmL6p
  IbA_Stored4p
  IbA_Tab8p IbA_Tab9p IbA_Tab11p IbA_Tab16p IbA_Cl1p IbA_Cl7p IbA_Cl9p IbA_Cl17p IbA_ClM3p IbA_Cl18p IbA_Cl19p.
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

(* copied from        's                   (        , lines 38-140) and IbA_LenSym3p's rod_below_img (        ),
   renamed; a framework candidate (g-residue) *)
Lemma cl_rod_below_img : ROD6P_HI <= AddrP.img_hi.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Section Sp0.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  (* zlib 1.4 (                 , STATEMENT EDITS, read off inflateBack + 0x54c `sd s1,16(sp)`): the arm's spill
     slot is FR + 16 (out; 1.3.1: strm at FR + 0), so the two spill lemmas take the slot's offset d <= 16 (as
     IbA_LenSym4p.ibframe_spo / ibmem_spo) *)
  (** the frame's tracked cells lie at FR + 24 and above: a store to a spill slot FR + d keeps them *)
  Lemma cl_ibframe_sp0 : forall (M : word -> option byte) (d x : Z), 0 <= d <= 16 ->
    ibframe v M -> ibframe v (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x)).
  Proof.
    intros M d x Hd Hfr. pose proof C as C'.
    destruct C' as [_ Csp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    assert (Ih : 0 <= AddrP.img_hi) by (apply Z.leb_le; vm_compute; reflexivity). unfold IB_FRAME in Csp1.
    assert (HA : agree_out [(bc_sp v - IB_FRAME + d, 8)] M
                   (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x))).
    { apply agree_out_wbytes; [apply agree_out_refl | unfold IB_FRAME; lia | rewrite length_Z_to_le_bytes; unfold IB_FRAME; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges]. lia. }
    destruct Hfr as (Fsv & F120 & F72 & F80 & F96 & F64 & F112 & F56 & F32 & F48 & F8 & F40 & F24 & F16 & F88 & F104).
    unfold ibframe, IB_FRAME in *.
    split.
    { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
      assert (Ho : 136 <= o <= 232).
      { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
      eapply cell_agree_out; [exact HA | intros y Hy Hin; cbn [in_franges] in Hin; cbn [Z.of_nat] in Hy; lia
                             | lia | lia | exact Fq]. }
    repeat match goal with |- _ /\ _ => split end;
      first [ exact I
            | eapply cell_agree_out; [exact HA | intros y Hy Hin; cbn [in_franges] in Hin; cbn [Z.of_nat] in Hy; lia
                                     | lia | lia | eassumption] ].
  Qed.

  (** IBMEM across the spill store (sd s1, 16(sp)) *)
  Lemma cl_ibmem_sp0 : forall (b : ibst) (I0 : Z) (M : word -> option byte) (d x : Z), 0 <= d <= 16 ->
    IBMEM v b I0 M -> IBMEM v b I0 (wbytes M (zw (bc_sp v - IB_FRAME + d)) (Z_to_le_bytes 8 x)).
  Proof.
    intros b I0 M d x Hd HM.
    pose proof C as C'.
    destruct C' as [Cret Csp CZ CS CC CW DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW CI DIf DIZ DIS DIC DIW OZ OC OS OW NI DNf DNZ DNS DNC DNW Sb].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4).
    assert (Ih : 0 <= AddrP.img_hi) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    destruct CC as (CC1 & CC2 & CC3). destruct CW as (CW1 & CW2 & CW3). destruct CI as (CI1 & CI2 & CI3).
    destruct NI as (NI1 & NI2 & NI3 & _).
    pose proof cl_rod_below_img as RB.
    unfold IB_FRAME in *.
    set (M' := wbytes M (zw (bc_sp v - 240 + d)) (Z_to_le_bytes 8 x)).
    assert (HA : agree_out [(bc_sp v - 240 + d, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | clear - Csp1 Ih Hd; lia | rewrite length_Z_to_le_bytes; clear - Csp2 Hd; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges]. clear - Hy. lia. }
    assert (HMm : forall y : word, M y <> None -> M' y <> None) by (intros y Hy; apply wbytes_grows, Hy).
    assert (Rod : forall y : word, ROD6P_LO <= bv_unsigned y < ROD6P_HI -> M' y = M y).
    { intros y Hy. apply HA. cbn [in_franges]. clear - Hy RB Csp1 Ih Hd. lia. }
    (* lia meets the context's separation disjunctions in every call: one fact per region, then clear them *)
    assert (DjS : forall a' n', bc_S v <= a' -> a' + n' <= bc_S v + 7176 -> disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy DfS Hd. lia. }
    assert (DjF : forall a' n', bc_sp v - 240 + 24 <= a' -> a' + n' <= bc_sp v -> disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy Hd. lia. }
    assert (DjZ : forall a' n', bc_ZP v <= a' -> a' + n' <= bc_ZP v + 112 -> disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy DfZ Hd. lia. }
    assert (DjC : forall a' n', bc_CP v <= a' -> a' + n' <= bc_CP v + 48 -> disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy DfC Hd. lia. }
    assert (DjW : forall a' n', bc_W v <= a' -> a' + n' <= bc_W v + bc_WN v -> disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' H1 H2 y Hy. cbn [in_franges]. clear - H1 H2 Hy DfW Hd. lia. }
    assert (DjI : forall a' n', (bc_NIN v <= a' /\ a' + n' <= bc_NIN v + bc_NN v)
                                \/ (bc_INP v <= a' /\ a' + n' <= bc_INP v + bc_INN v) ->
                                disj_franges [(bc_sp v - 240 + d, 8)] a' n').
    { intros a' n' Ha y Hy. cbn [in_franges]. clear - Ha Hy DNf DIf Hd. lia. }
    pose proof (cl_ibframe_sp0 M d x Hd) as FrS. unfold IB_FRAME in FrS. fold M' in FrS.
    clear Cret DfZ DfS DfC DfW DZS DZC DZW DSC DSW DCW DIf DIZ DIS DIC DIW OZ OC OS OW DNf DNZ DNS DNC DNW Sb.
    destruct HM as [Mrod Mmode Mlast Mws Mwh Mwin Mwc Min Mnx Mrng Mctx Minp Mzs Mtab Mfr MmF MmZ MmS MmW MmC Marr].
    destruct Mrng as (Mrng0 & Mrng1).
    constructor; try unfold IB_FRAME in *; fold M'.
    - intros y Hy. rewrite (Rod y Hy). exact (Mrod y Hy).
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mmode].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mlast].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mws].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwh].
    - eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact Mwin].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact Mwc].
    - destruct Mrng1 as [H0|Mr]; [intros j Hj; lia|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Min].
    - eapply cell_agree_out; [exact HA | apply DjF; lia | lia | lia | exact Mnx].
    - split; [exact Mrng0 | exact Mrng1].
    - destruct Mctx as (Cinp & Cinn & Csrv & Ctot & Ccal & Cstp & Chh).
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinp]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cinn]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Csrv]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ctot]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Ccal]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Cstp]|].
      eapply cell_agree_out; [exact HA | apply DjC; lia | lia | lia | exact Chh].
    - intros H. destruct (Minp H) as [Hl Hc]. split; [exact Hl|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct Mzs as (Zm & Zs).
      split; eapply cell_agree_out; [exact HA | apply DjZ; lia | lia | lia | exact Zm
                                     | exact HA | apply DjZ; lia | lia | lia | exact Zs].
    - intros Hm. destruct (Mtab Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; lia | lia | lia | exact T4]|].
      intros o Ho. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o Ho)].
    - exact (FrS Mfr).
    - intros y Hy. apply HMm, MmF, Hy.
    - intros y Hy. apply HMm, MmZ, Hy.
    - intros y Hy. apply HMm, MmS, Hy.
    - intros y Hy. apply HMm, MmW, Hy.
    - intros y Hy. apply HMm, MmC, Hy.
    - eapply ibarrs_agree; [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact Marr].
  Qed.
End Sp0.

Section TabArm.
  Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Hypothesis ITABLE : itable_run6p.

  Lemma tab_arm : forall (b : ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    IBMEM v b I0 M -> IBFIX v R -> IBVARS v (b_w b) R -> is_mode (w_s (b_w b)) = TABLE ->
    0 <= ir_bits (w_r (b_w b)) < 64 -> 0 <= ir_hold (w_r (b_w b)) < 2 ^ ir_bits (w_r (b_w b)) ->
    SA v b -> mapped M (bc_sp v - IB_FRAME - 4096) 4096 -> snd (ZArmsGen.ib_in (b_i b)) = [] ->
    exists R' M' pc', msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R' (zw pc') M' s6p_rom)
      /\ ib_arm_postL v (back_TABLE ZArmsGen.ib_in b) M R' M' pc'.
  Proof.
    intros b I0 R M HM HF HV Hm Hb Hh HS Hcs Hn.
    destruct (tab_hdr v C ITABLE b I0 R M HM HF HV Hm Hb Hh HS Hcs) as (R1 & M1 & pc1 & MS1 & TP).
    pose proof HS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSz & _).
    pose proof HM as HM'. destruct HM' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Marr].
    destruct Marr as (L1 & L2 & L3 & _ & _ & _ & B1 & B2 & B3 & _ & _).
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ _ _ _ _ _ _ _ _ _ _ CI _ _ _ _ _ _ _ OS _ NI _ _ _ _ _ Sb].
    destruct CS as (CS1 & CS2 & CS3). destruct CI as (CI1 & CI2 & CI3). destruct NI as (NI1 & NI2 & NI3 & NI4).
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3).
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
    pose proof TK as (T18 & T21 & T20 & T27 & T19 & T25 & Tb & Th & Ti).
    pose proof HF1 as (F2 & F26 & F22 & F9 & F23 & F24 & _).
    pose proof HI1 as (Hnl & Hnd & _).
    pose proof HM1 as HM1'. destruct HM1' as [Mrod1 _ _ _ _ _ _ _ _ (Hv0 & Hv1) _ _ _ _ _ MmF1 _ MmS1 _ _ _].
    assert (Hhv31 : 0 <= ir_have (w_r (b_w b1)) < 2 ^ 31).
    { split; [lia|]. destruct Hv1 as [H0|[Hr|Hr]]; [clear - H0 Hv0; lia | clear - Hr Hv0 NI3; lia | clear - Hr Hv0 CI3; lia]. }
    clear Hv1.
    (* CODELENS' entry: have = 0 to state + 156, out (s1) to FR + 16 *)
    unfold IB_FRAME in Csp1, Csp2, Sb.
    destruct (cl_entry M1 R1 (bc_sp v - IB_FRAME) (bc_S v) AddrP.f_ib_out (is_nlen (w_s (b_w b1)))
                (is_ndist (w_s (b_w b1))) F2 F26 F24 ltac:(unfold IB_FRAME; lia)
                ltac:(unfold IB_FRAME; rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) CS3
                ltac:(vm_compute; split; reflexivity) Hnl Hnd
                ltac:(left; unfold IB_FRAME; lia) C132 C136 ltac:(intros y Hy; apply MmS1; lia)
                ltac:(intros y Hy; apply MmF1; unfold IB_FRAME in *; lia))
      as (R2 & MSe & R2_12 & R2_10 & FR2).
    set (M2 := wbytes (wbytes M1 (zw (bc_S v + 156)) (Z_to_le_bytes 4 0)) (zw (bc_sp v - IB_FRAME + 16))
                      (Z_to_le_bytes 8 AddrP.f_ib_out)) in *.
    assert (HE : cle v b1 I1 R2 M2).
    { unfold cle. cbv zeta.
      split; [subst M2; apply (cl_ibmem_sp0 v C); [lia|]; apply (ibmem_sfree v C b1 I1 M1);
              [exact HM1 | rewrite length_Z_to_le_bytes; lia]|].
      split; [unfold IBFIX; rewrite !FR2 by reflexivity; exact HF1|].
      split.
      { unfold IBVARS. cbv zeta. rewrite !FR2 by reflexivity.
        split; [exact T18|]. split; [exact T21|]. split; [exact T20|]. split; [exact T27 | exact T19]. }
      split; [rewrite FR2 by reflexivity; exact T25|].
      split; [subst M2; apply cell_write_same; unfold IB_FRAME; lia|].
      split; [exact Tb|]. split; [exact Th|]. split; [exact Ti|]. split; [exact R2_12|].
      split.
      { unfold clcells. subst M2.
        split; [apply cell_write_other; [apply cell_write_other; [exact C132 | ..] | ..];
                rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact C136 | ..] | ..];
                rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
        split; [apply cell_write_other; [rewrite Hh0; apply cell_write_same; lia | ..];
                rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact C104 | ..] | ..];
                rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia|].
        apply cell_write_other; [apply cell_write_other; [exact C120 | ..] | ..];
          rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
      split; [exact HI1|]. split; [exact Hm1|]. split; [rewrite Ei; exact Hn | rewrite Ei; exact HSz]. }
    (* the loop *)
    assert (Hk : is_nlen (w_s (b_w b1)) + is_ndist (w_s (b_w b1)) - is_have (w_s (b_w b1)) <= Z.of_nat 320%nat)
      by (change (Z.of_nat 320%nat) with 320; lia).
    destruct (cl_loop v C 320%nat 321 b1 I1 R2 M2 HE Hk ltac:(change (Z.of_nat 320%nat) with 320; lia))
      as (R3 & M3 & pc3 & MS3 & MF3 & POST).
    rewrite (proj2 (Z.ltb_lt _ _)) in MS3 by lia.
    assert (MF13 : ib_mframe v M M3).
    { eapply ib_mframe_trans; [exact MF1|]. eapply ib_mframe_trans; [| exact MF3].
      subst M2. eapply ib_mframe_trans; [| apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia].
      apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia. }
    assert (MS13 : msteps DPImg.psegs (mkst R (zw (pcb_arm TABLE)) M s6p_rom) (mkst R3 (zw pc3) M3 s6p_rom))
      by exact (msteps_trans DPImg.psegs _ _ _ MS1 (msteps_trans DPImg.psegs _ _ _ MSe MS3)).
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
        exists R4, M4, pcb_disp. split; [exact (msteps_trans DPImg.psegs _ _ _ MS13 MS4)|].
        rewrite (lift_run back_tables_am b2 tt w' HT). left.
        split; [exact (ib_mframe_trans v _ _ _ MF13 MF4)|].
        split; [reflexivity|]. split; [exists I2; exact HM4|]. split; [exact HF4|]. split; [exact HV4 | exact G4].
      + destruct (cl_tab_d v C ITABLE b2 I2 R4 M4 HL Hr0 He1 Hcs4)
          as (R5 & M5 & pc5 & MS5 & MF5 & w' & HT & HM5 & HF5 & HV5 & [(-> & G5) | (-> & Hlen)]).
        * (* the distances table refused *)
          exists R5, M5, pcb_disp.
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS13 (msteps_trans DPImg.psegs _ _ _ MS4 MS5))|].
          rewrite (lift_run back_tables_am b2 tt w' HT). left.
          split; [exact (ib_mframe_trans v _ _ _ MF13 (ib_mframe_trans v _ _ _ MF4 MF5))|].
          split; [reflexivity|]. split; [exists I2; exact HM5|]. split; [exact HF5|]. split; [exact HV5 | exact G5].
        * (* both tables built: LEN's arm *)
          exists R5, M5, (pcb_arm LEN).
          split; [exact (msteps_trans DPImg.psegs _ _ _ MS13 (msteps_trans DPImg.psegs _ _ _ MS4 MS5))|].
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
