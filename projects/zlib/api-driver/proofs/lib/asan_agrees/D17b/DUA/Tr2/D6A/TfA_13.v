(*                           (                      ; planner               's written             , released by
                     ,                                       ): C5 DUA relabel of the UNREPLAYED 11-15 ASan text (tree
   a1) D17b/D6A/TfA_13.v:         's hand-over base (relabel_a1 + repath_a1, md5                                 ) below this header, with the
   SPEED edits of the note at its end. RETARGET: the pcs are `waddr! (AddrA.f_<function> + 0x..)` forms; no other image value in the text.
   Statements: the 11-15 statements with module paths renamed only.
   SPEED EDITION (    ; SUPERSEDES my plain edition         , whose SLOW row it answers): side_closer's
   alternatives in the order of the goals each closed in a profile build (9,7,4,10 first; under `solve` each
   alternative closes a goal or fails, so the same goals close). Statements unchanged. *)
(*                     (                    ): r2 port of         D17b/D6A/TfA_13.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 10: the inline scan_tree over dyn_dtree (the twin of the dyn_ltree one),
   its set-up (+0x610 .. +0x6c4: max_code and dyn_ltree[0].Len behind their shadow checks, the guard store
   dyn_ltree[max_code + 1].Len = 0xffff) and the whole scan (s2phaseA, D6S/TFB6_6's s1phase), and the three build_tree
   call set-ups (gA: +0x3ac, +0x3b8, +0x840). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel ScanModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_1w TfA_3 TfA_4 TfA_11 TfA_12.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1 TFB6u_3 CompressBlk6u_1 SendTree6u_1 SendTree6u_5 ScanTree6u.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* a shadow byte by sh_rd, a tree entry through the function environment, else BtTac6a's (cells / cell) *)
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | pb ?tt ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
                    eapply (CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 112).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.

Local Ltac side_closer :=
  try solve [ intros; cbn [TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | cbn [TFB6u_1.tfF]; symex_read_auto
            | cbn [TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | sh_rd
            | sh_sep
            | symmetry; apply zw_u
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | symexF_acc ].

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 strm, 38 data_type mod 2 ^ 32 *)
Definition dVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 32); (39%nat, 2 ^ 64)].
Definition KPA : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (20, EVar 34); (21, EVar 35); (23, ELit 2147450880);
   (8, EAdd (EVar 32) (ELit 5912)); (24, EAdd (EVar 32) (ELit 2047)); (19, EAdd (EVar 32) (ELit 2506));
   (2, EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(* open an FI memory: the state's cells and bounds, its zero shadow, the footprint's ranges *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (arrays_fc s6a_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6a_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6a_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (tfa_amS HH) as HAS; unfold dsl_SIZE in HAS; pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (tfa_amF HH) as HAF; unfold TFB_FRAME6a, BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (tfa_rS HH) as HRS; unfold dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (tfa_rI HH) as HRI.


Local Abbreviation SK := (TfA_11.SK S sp bufp len last).
Local Abbreviation SH := (TfA_11.SH S sp bufp len last).
Local Abbreviation s2loopA := (TfA_12.s2loopA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_fi := (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_trans := (TfA_1w.fiw_trans F mem0 mem S p PBL sp L LB).

Local Ltac runs fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in TfA_11.sVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs TfA_11.sC fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K23 & K18x & K24 & K19 & K2).
Local Ltac skregs HR Hfr := unfold TfA_11.SK; split; [unfold TfA_3.KR; bt_regs_of HR Hfr | bt_regs_of HR Hfr].

Lemma BR_st_dl_atA : forall m Y t i v a,
  BR6a F mem0 S p PBL m Y -> 0 <= i < tsize t -> a = S + toff t + 4 * i + 2 ->
  BR6a F mem0 S p PBL (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_dl Y t (arr_set (tree_dl Y t) i (wrap16 v))).
Proof. intros m Y t i v a HB Hi ->. apply (BR_st_dl _ _ _ _ F mem0 S p PBL HLb (tfa_FS HH)); assumption. Qed.

Definition scnts0 (X : deflate_state) : Z * Z := if Len X TD 0 =? 0 then (138, 3) else (7, 4).
Definition PRECL : list reg := [5; 6; 7; 13; 14; 15; 16; 17; 22; 29; 31]%bv.

Local Ltac rod_t HRC MS :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              apply MS; lia
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_t :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TfA_1w.G2; cbn [app];
              apply sub_franges_here; unfold dsl_SIZE; cbn; lia ]);
  apply agree_out_refl.
Local Ltac gr_t := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat apply wbytes_grows; exact Hx.

Local Ltac pre_fin HF0 HB HRC MS HR Hfr mc :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch M with
      | wbytes ?M0 (zw ?a1) (Z_to_le_bytes 2 ?v1) =>
          let H1 := fresh "HBR" in
          pose proof (BR_st_dl_atA M0 _ TD (mc + 1) v1 a1 HB ltac:(cbn; lia) ltac:(cbn; lia)) as H1;
          exists R, M; split; [exact H|];
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ M _ _ HF0);
                   [ eapply BR_eqst; [exact H1|] | rod_t HRC MS | ag_t | gr_t ] |];
          split; [ unfold TfA_11.SH; split; [skregs HR Hfr|]; bt_regs_of HR Hfr | bt_fr_weak Hfr ]
      end
  end.

Lemma s2preA : forall regs m1 m X,
  FI m1 m X -> SK regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= ds_d_max_code X /\ ds_d_max_code X + 1 < 61 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X) i < 65536) ->
  (forall i, 0 <= i <= ds_d_max_code X -> 0 <= Len X TD i <= 15) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x610)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x6c4)) : word) m' s6a_rom)
    /\ FIW m1 m m' (set_Len X TD (ds_d_max_code X + 1) 65535)
    /\ SH (ds_d_max_code X) R 0 (-1) (Len X TD 0) 0 (fst (scnts0 X)) (snd (scnts0 X))
    /\ (forall r : reg, reg_in r PRECL = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK Hbufp Hmc Hdl Hl15. pose proof HF as HF0. open_fi HF. destruct HK as (HKR & K16x & K10x & K11x & K12x & K6x & K7x). kd HKR.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (dsl_d_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cmc.
  pose proof (Hdl 0 ltac:(lia)) as R0. pose proof (Hl15 0 ltac:(lia)) as V0.
  assert (E0 : pb (ds_dyn_dtree_dl X) 0 = Len X TD 0) by (unfold Len; apply CompressBlk6u_1.pb_small; exact R0).
  unfold scnts0. unfold Len in *. cbn [tree_dl] in *.
  destruct (Z.eqb_spec (arr_get (ds_dyn_dtree_dl X) 0) 0) as [CZ|CZ]; cbn [fst snd].
  - runs 60%nat [false; false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EApp1 2 (ELit 0))] TfA_4.KPA
        [S; last; len; bufp; SP; ds_d_max_code X] X.
    pre_fin HF0 HB HRC MS HR Hfr (ds_d_max_code X).
    all: try (unfold set_Len, set_Dad; cbn [tree_dl set_tree_dl]; reflexivity).
    all: try (cbn [TFB6u_1.tfF]; rewrite E0, ?CZ; first [reflexivity | apply bv_eq; vm_compute; reflexivity]).
    all: try (apply bv_eq; vm_compute; reflexivity).
  - runs 60%nat [false; false; false; false; false]
        [RVal (ELit 0); RVal (ELit 0); RVal (EVar 37); RVal (ELit 0); RVal (EApp1 2 (ELit 0))] TfA_4.KPA
        [S; last; len; bufp; SP; ds_d_max_code X] X.
    pre_fin HF0 HB HRC MS HR Hfr (ds_d_max_code X).
    all: try (unfold set_Len, set_Dad; cbn [tree_dl set_tree_dl]; reflexivity).
    all: try (cbn [TFB6u_1.tfF]; rewrite E0; first [reflexivity
              | replace (0 <? arr_get _ 0) with true by (symmetry; apply Z.ltb_lt; lia); apply bv_eq; vm_compute; reflexivity]).
    all: try (apply bv_eq; vm_compute; reflexivity).
Qed.



Lemma s2phaseA : forall regs m1 m X,
  FI m1 m X -> SK regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= ds_d_max_code X /\ ds_d_max_code X + 1 < 61 ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X) i < 65536) ->
  (forall i, 0 <= i <= ds_d_max_code X -> 0 <= Len X TD i <= 15) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X) i < 65536) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x610)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x840)) : word) m' s6a_rom)
    /\ FIW m1 m m' (scan_tree X TD (ds_d_max_code X))
    /\ SK R
    /\ (forall r : reg, reg_in r (PRECL ++ TfA_11.SCL) = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK Hbufp Hmc Hdl Hl15 Hty.
  set (mc := ds_d_max_code X) in *.
  destruct (s2preA regs m1 m X HF HK Hbufp Hmc Hdl Hl15) as (R1 & ma & Hms1 & HF1 & HSH1 & Hfr1).
  assert (HTL : arr_len (tree_dl X TD) = 61).
  { destruct HF as (HBx & _). destruct HBx as (_ & _ & HL & _). apply (tree_lens_dl X TD) in HL. exact HL. }
  set (X1 := set_Len X TD (mc + 1) 65535) in *.
  assert (EL : forall i, i <> mc + 1 -> Len X1 TD i = Len X TD i).
  { intros i Hi. subst X1. rewrite Len_set_Len by (rewrite HTL; lia).
    replace (mc + 1 =? i) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  assert (Hdl1 : forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X1) i < 65536).
  { intros i Hi. change (ds_dyn_dtree_dl X1) with (tree_dl X1 TD). subst X1. unfold set_Len, set_Dad.
    rewrite tree_dl_set_tree_dl. rewrite arr_get_set.
    destruct (_ && _); [rewrite wrap16_mod'; change (2 ^ 16) with 65536; apply Z.mod_pos_bound; lia | apply Hdl; exact Hi]. }
  assert (Hl151 : forall i, 0 <= i <= mc -> 0 <= Len X1 TD i <= 15) by (intros i Hi; rewrite EL by lia; apply Hl15; exact Hi).
  assert (Hty1 : forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X1) i < 65536) by (intros i Hi; subst X1; apply Hty; exact Hi).
  assert (HB0 : SendTree6u_5.BND (-1) (Len X TD 0) 0 (fst (scnts0 X)) (snd (scnts0 X))).
  { pose proof (Hl15 0 ltac:(lia)) as L0. unfold SendTree6u_5.BND, SendTree6u_5.cnts, scnts0.
    destruct (Z.eqb_spec (Len X TD 0) 0); cbn [fst snd]; [repeat split; lia|].
    replace (Len X TD 0 =? -1) with false by (symmetry; apply Z.eqb_neq; lia). repeat split; lia. }
  destruct (s2loopA m1 mc Hmc Hbufp (Datatypes.S (Z.to_nat (mc + 1))) 0 ltac:(lia) ltac:(lia) R1 ma X1 (-1) (Len X TD 0) 0
              (fst (scnts0 X)) (snd (scnts0 X)) (fiw_fi _ _ _ _ HF1) HSH1 ltac:(lia) HB0 ltac:(symmetry; apply EL; lia) Hdl1 Hl151 Hty1)
    as (R2 & mb & Hms2 & HF2 & HSK2 & Hfr2).
  exists R2, mb. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split.
  { unfold scan_tree. fold mc. unfold scnts0 in HF2. replace (mc + 1 - 0) with (mc + 1) in HF2 by lia. subst X1.
    destruct (Len X TD 0 =? 0); exact (fiw_trans _ _ _ _ _ _ HF1 HF2). }
  split; [exact HSK2|].
  intros r Hr. apply reg_in_app in Hr. destruct Hr as [Hr1 Hr2].
  rewrite (Hfr2 r Hr2). apply Hfr1. exact Hr1.
Qed.

End Walk.
End FXG.
