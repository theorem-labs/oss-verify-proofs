(*                           (                      ; planner               's written             , released by
                     ,                                       ): C5 DUA relabel of the UNREPLAYED 11-15 ASan text (tree
   a1) D17b/D6A/TfA_12.v:         's hand-over base (relabel_a1 + repath_a1, md5                                 ) below this header, with the
   SPEED edits of the note at its end. RETARGET: the pcs are `waddr! (AddrA.f_<function> + 0x..)` forms; no other image value in the text.
   Statements: the 11-15 statements with module paths renamed only.
   SPEED EDITION (    ; SUPERSEDES my plain edition         , whose SLOW row it answers): side_closer's
   alternatives in the order of the goals each closed in a profile build (9,7,11,4,3,6 first; under `solve` each
   alternative closes a goal or fails, so the same goals close). Statements unchanged. *)
(*                     (                    ): r2 port of         D17b/D6A/TfA_12.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 9: the inline scan_tree over dyn_dtree (the twin of the dyn_ltree one),
   its update block (+0x6e8 .. +0x718 / +0x77c: bl_tree[curlen] / [REP_3_6] / [REPZ_3_10] / [REPZ_11_138].Freq, each
   behind its shadow check; D6S/TFB6_6's s1upd over sc_upd) and the loop (s2loopA, D6S's s1loop over ASan's blocks). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_1w TfA_3 TfA_4 TfA_11.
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
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | cbn [TFB6u_1.tfF]; symex_read_auto
            | change (2 ^ 3) with 8 in *; zcond_close
            | sh_sep
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | sh_rd
            | symmetry; apply zw_u
            | cbn [TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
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
Local Abbreviation SD := (TfA_11.SD S sp bufp len last).
Local Abbreviation SG := (TfA_11.SG S sp bufp len last).
Local Abbreviation s2h_emitA := (TfA_11.s2h_emitA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation s2h_contA := (TfA_11.s2h_contA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation s2tnzA := (TfA_11.s2tnzA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation s2tzA := (TfA_11.s2tzA F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).

Lemma wrap16_szwrap16_add : forall x y, wrap16 (szwrap 16 x + y) = wrap16 (x + y).
Proof.
  intros x y. rewrite !wrap16_mod'. rewrite <- Zplus_mod_idemp_l, (szwrap_eqm 16 x) by lia. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma wrap16_pb_add : forall (b : arr) i y, wrap16 (pb b i + y) = wrap16 (arr_get b i + y).
Proof. intros b i y. unfold pb. rewrite !wrap16_mod'. change 65536 with (2 ^ 16). rewrite Zplus_mod_idemp_l. reflexivity. Qed.
Lemma wrap16_szpb_add : forall (b : arr) i y, wrap16 (szwrap 16 (pb b i) + y) = wrap16 (arr_get b i + y).
Proof. intros b i y. rewrite wrap16_szwrap16_add. apply wrap16_pb_add. Qed.

Lemma BR_st_blfcA : forall m Y i v a,
  BR6a F mem0 S p PBL m Y -> 0 <= i < 39 -> a = S + 2748 + 4 * i ->
  BR6a F mem0 S p PBL (wbytes m (zw a) (Z_to_le_bytes 2 v)) (set_tree_fc Y TB (arr_set (tree_fc Y TB) i (wrap16 v))).
Proof.
  intros m Y i v a HB Hi ->. change (S + 2748) with (S + toff TB).
  apply (BR_st_fc _ _ _ _ F mem0 S p PBL HLb (tfa_FS HH)); [exact HB | cbn; lia].
Qed.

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

Local Ltac skd H := destruct H as (HKR & Kbl & K16 & K18 & K17 & Kfour & Knine).
Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K23 & K18x & K24 & K19 & K2).
Local Ltac skregs HR Hfr := unfold TfA_11.SK; split; [unfold TfA_3.KR; bt_regs_of HR Hfr | bt_regs_of HR Hfr].
Local Ltac plm := rewrite ?Z.mod_mod by lia; reflexivity.

(* the stores are in the state: FIW by fiw_step (the writes stay in GC) *)
Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_fi := (TfA_1w.fiw_fi F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_refl := (TfA_1w.fiw_refl F mem0 mem S p PBL sp L LB).
Local Abbreviation fiw_trans := (TfA_1w.fiw_trans F mem0 mem S p PBL sp L LB).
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

Local Ltac upd_finA HF0 Hms HB HRC MS i1 i2 tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      lazymatch M with
      | wbytes (wbytes ?M0 (zw ?a1) (Z_to_le_bytes 2 ?v1)) (zw ?a2) (Z_to_le_bytes 2 ?v2) =>
          let H1 := fresh "HBR" in let H2 := fresh "HBR" in
          pose proof (BR_st_blfcA M0 _ i1 v1 a1 HB ltac:(lia) ltac:(lia)) as H1;
          pose proof (BR_st_blfcA _ _ i2 v2 a2 H1 ltac:(lia) ltac:(lia)) as H2; clear H1;
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ M _ _ HF0);
                   [ eapply BR_eqst; [exact H2|] | rod_t HRC MS | ag_t | gr_t ]
                 | tregs ]
      | wbytes ?M0 (zw ?a1) (Z_to_le_bytes 2 ?v1) =>
          let H1 := fresh "HBR" in
          pose proof (BR_st_blfcA M0 _ i1 v1 a1 HB ltac:(lia) ltac:(lia)) as H1;
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ M _ _ HF0);
                   [ eapply BR_eqst; [exact H1|] | rod_t HRC MS | ag_t | gr_t ]
                 | tregs ]
      end
  end.

Local Ltac freq_eq :=
  unfold set_Freq, Freq; cbn [tree_fc set_tree_fc TFB6u_1.tfF]; dsred;
  repeat first [ reflexivity | lia
               | rewrite arr_get_set_other by lia
               | lazymatch goal with |- wrap16 ?a = wrap16 (arr_get ?b ?i + ?y) =>
                   replace a with (szwrap 16 (pb b i) + y) by lia; apply wrap16_szpb_add end
               | f_equal ].

Local Ltac sgregs HR Hfr := split; [| bt_fr_weak Hfr]; unfold TfA_11.SG; split; [skregs HR Hfr|]; bt_regs_of HR Hfr.

Lemma s2updA : forall regs m1 m X mc n pl c nl k mx mn,
  FI m1 m X -> SD mc regs n pl c nl k mx mn -> 0 <= mc /\ mc + 1 < 61 -> 0 <= n <= mc -> 0 <= c <= 15 ->
  0 <= nl < 65536 -> 0 <= k < mx -> mx <= 138 -> 0 <= mn < 10 -> (pl = -1 \/ 0 <= pl <= 15) -> 0 <= bufp < 2 ^ 64 ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X) i < 65536) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x6e8)) : word) m s6a_rom)
           (mkst R (TfA_11.STGT nl) m' s6a_rom)
    /\ FIW m1 m m' (ScanTree6u.sc_upd X mn c pl (k + 1))
    /\ (SG mc R n c nl /\ (forall r : reg, reg_in r TfA_11.SCL = false -> getr R r = getr regs r)).
Proof.
  intros regs m1 m X mc n pl c nl k mx mn HF HSD Hmc Hn Hc Hnl Hk Hmx Hmn Hpl Hbufp Hty.
  open_fi HF. destruct HSD as (HSK & Pp13 & Pp5 & P17 & P28 & P15 & P30 & P31 & P14 & P29 & P22). skd HSK. kd HKR.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HB as (_ & _ & HTL & _). unfold tree_lens in HTL. cbn [tree_fc tree_dl] in HTL.
  assert (Evc : forall i, 0 <= i < 39 -> pb (ds_bl_tree_fc X) i = arr_get (ds_bl_tree_fc X) i)
    by (intros i Hi; apply CompressBlk6u_1.pb_small; apply Hty; exact Hi).
  pose proof (Evc c ltac:(lia)) as Evc0. pose proof (Evc 16 ltac:(lia)) as Ev16.
  pose proof (Evc 17 ltac:(lia)) as Ev17. pose proof (Evc 18 ltac:(lia)) as Ev18.
  unfold TfA_11.STGT, ScanTree6u.sc_upd. change REP_3_6 with 16. change REPZ_3_10 with 17. change REPZ_11_138 with 18.
  destruct (Z.ltb_spec (k + 1) mn) as [Cm|Cm].
  { destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    - runs 40%nat [false; false; true] [RVal (ELit 0); RVal (EApp1 3 (EVar 39))] TfA_11.SDP
          [S; last; len; bufp; SP; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn] X.
      upd_finA HF Hms HB HRC MS c c ltac:(sgregs HR Hfr). all: freq_eq.
    - runs 40%nat [false; false; false] [RVal (ELit 0); RVal (EApp1 3 (EVar 39))] TfA_11.SDP
          [S; last; len; bufp; SP; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn] X.
      upd_finA HF Hms HB HRC MS c c ltac:(sgregs HR Hfr). all: freq_eq. }
  replace (k + 1 <=? 10) with (k <=? 9) by (destruct (Z.leb_spec (k + 1) 10), (Z.leb_spec k 9); try reflexivity; lia).
  destruct (Z.eqb_spec c 0) as [Cz|Cz]; cbn [negb].
  { subst c.
    destruct (Z.leb_spec k 9) as [Kn9|Kn9]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
    - runs 40%nat [true; true; false; false; false] [RVal (ELit 0); RVal (EApp1 3 (ELit 17))] TfA_11.SDP
          [S; last; len; bufp; SP; mc; n; 0; nl; k; pl mod 2 ^ 64; mx; mn] X.
      upd_finA HF Hms HB HRC MS 17 17 ltac:(sgregs HR Hfr). all: freq_eq.
    - runs 40%nat [true; true; false; false; true] [RVal (ELit 0); RVal (EApp1 3 (ELit 17))] TfA_11.SDP
          [S; last; len; bufp; SP; mc; n; 0; nl; k; pl mod 2 ^ 64; mx; mn] X.
      upd_finA HF Hms HB HRC MS 17 17 ltac:(sgregs HR Hfr). all: freq_eq.
    - runs 40%nat [true; true; true; false; false] [RVal (ELit 0); RVal (EApp1 3 (ELit 18))] TfA_11.SDP
          [S; last; len; bufp; SP; mc; n; 0; nl; k; pl mod 2 ^ 64; mx; mn] X.
      upd_finA HF Hms HB HRC MS 18 18 ltac:(sgregs HR Hfr). all: freq_eq.
    - runs 40%nat [true; true; true; false; true] [RVal (ELit 0); RVal (EApp1 3 (ELit 18))] TfA_11.SDP
          [S; last; len; bufp; SP; mc; n; 0; nl; k; pl mod 2 ^ 64; mx; mn] X.
      upd_finA HF Hms HB HRC MS 18 18 ltac:(sgregs HR Hfr). all: freq_eq. }
  destruct (Z.eqb_spec c pl) as [Ecp|Ecp]; cbn [negb]; destruct (Z.eqb_spec nl 0) as [Enl|Enl].
  - runs 40%nat [true; false; true; false; false] [RVal (ELit 0); RVal (EApp1 3 (ELit 16))] TfA_11.SDP
        [S; last; len; bufp; SP; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn] X.
    upd_finA HF Hms HB HRC MS 16 16 ltac:(sgregs HR Hfr). all: freq_eq.
  - runs 40%nat [true; false; true; false; true] [RVal (ELit 0); RVal (EApp1 3 (ELit 16))] TfA_11.SDP
        [S; last; len; bufp; SP; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn] X.
    upd_finA HF Hms HB HRC MS 16 16 ltac:(sgregs HR Hfr). all: freq_eq.
  - runs 40%nat [true; false; false; false; false; false]
        [RVal (ELit 0); RVal (EApp1 3 (EVar 39)); RVal (ELit 0); RVal (EApp1 3 (ELit 16))] TfA_11.SDP
        [S; last; len; bufp; SP; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn] X.
    upd_finA HF Hms HB HRC MS c 16 ltac:(sgregs HR Hfr). all: freq_eq.
  - runs 40%nat [true; false; false; false; false; true]
        [RVal (ELit 0); RVal (EApp1 3 (EVar 39)); RVal (ELit 0); RVal (EApp1 3 (ELit 16))] TfA_11.SDP
        [S; last; len; bufp; SP; mc; n; c; nl; k; pl mod 2 ^ 64; mx; mn] X.
    upd_finA HF Hms HB HRC MS c 16 ltac:(sgregs HR Hfr). all: freq_eq.
Qed.


Local Ltac frc2 a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr; rewrite (a r Hr); exact (b r Hr).

Lemma s2loopA : forall m1 mc, 0 <= mc /\ mc + 1 < 61 -> 0 <= bufp < 2 ^ 64 ->
  forall f n, 0 <= n -> mc + 1 - n <= Z.of_nat f ->
  forall regs m X pl c k mx mn,
    FI m1 m X -> SH mc regs n pl c k mx mn -> n <= mc -> SendTree6u_5.BND pl c k mx mn -> c = Len X TD n ->
    (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X) i < 65536) ->
    (forall i, 0 <= i <= mc -> 0 <= Len X TD i <= 15) ->
    (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X) i < 65536) ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x6c4)) : word) m s6a_rom)
             (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x840)) : word) m' s6a_rom)
      /\ FIW m1 m m' (scan_tree_loop (Z.to_nat (mc + 1 - n)) X TD mc n pl c k mx mn)
      /\ SK R
      /\ (forall r : reg, reg_in r TfA_11.SCL = false -> getr R r = getr regs r).
Proof.
  intros m1 mc Hmc Hbufp. induction f as [|f IH];
    intros n Hn0 Hf regs m X pl c k mx mn HF HSH Hn HBd Ec Hdl Hl15 Hty; [exfalso; lia|].
  pose proof (SendTree6u_5.BND_facts _ _ _ _ _ HBd) as (Bmx & Bmn & Bc0 & Bc1 & Bc2). pose proof HBd as (Bpl & Bc & Bk & Bcn).
  pose proof (Hdl (n + 1) ltac:(lia)) as R1.
  replace (Z.to_nat (mc + 1 - n)) with (Datatypes.S (Z.to_nat (mc + 1 - (n + 1)))) by lia.
  rewrite ScanTree6u.scan_loop_S'. replace (n <=? mc) with true by (symmetry; apply Z.leb_le; lia). cbv zeta.
  set (nl := Len X TD (n + 1)) in *.
  assert (Rnl : 0 <= nl < 65536) by (unfold nl, Len; exact R1).
  assert (IHn : forall R' m' X' pl' c' k' mx' mn',
            FI m1 m' X' -> SH mc R' (n + 1) pl' c' k' mx' mn' -> n + 1 <= mc -> SendTree6u_5.BND pl' c' k' mx' mn' ->
            c' = Len X' TD (n + 1) ->
            (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X') i < 65536) ->
            (forall i, 0 <= i <= mc -> 0 <= Len X' TD i <= 15) ->
            (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X') i < 65536) ->
            exists R m'', mstepsF s6a_segs RNG (mkst R' ((waddr! (AddrA.f__tr_flush_block + 0x6c4)) : word) m' s6a_rom)
                                  (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x840)) : word) m'' s6a_rom)
              /\ FIW m1 m' m'' (scan_tree_loop (Z.to_nat (mc + 1 - (n + 1))) X' TD mc (n + 1) pl' c' k' mx' mn')
              /\ SK R /\ (forall r : reg, reg_in r TfA_11.SCL = false -> getr R r = getr R' r)).
  { intros. apply (IH (n + 1)); try assumption; lia. }
  assert (LATCH : forall R' m' X' pl' c' k' mx' mn',
            FI m1 m' X' -> SH mc R' (n + 1) pl' c' k' mx' mn' -> (n + 1 <= mc -> SendTree6u_5.BND pl' c' k' mx' mn') ->
            c' = Len X' TD (n + 1) ->
            (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X') i < 65536) ->
            (forall i, 0 <= i <= mc -> 0 <= Len X' TD i <= 15) ->
            (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X') i < 65536) ->
            exists R m'', mstepsF s6a_segs RNG (mkst R' (TfA_11.SNEXT mc n) m' s6a_rom)
                                  (mkst R ((waddr! (AddrA.f__tr_flush_block + 0x840)) : word) m'' s6a_rom)
              /\ FIW m1 m' m'' (scan_tree_loop (Z.to_nat (mc + 1 - (n + 1))) X' TD mc (n + 1) pl' c' k' mx' mn')
              /\ SK R /\ (forall r : reg, reg_in r TfA_11.SCL = false -> getr R r = getr R' r)).
  { intros R' m' X' pl' c' k' mx' mn' HF' HSH' HB' Ec' Hdl' Hl15' Hty'. unfold TfA_11.SNEXT.
    destruct (Z.eqb_spec (n + 1) (mc + 1)) as [En|En].
    - rewrite scan_loop_out by lia. exists R', m'. split; [apply mstepsF_refl|]. split; [exact (fiw_refl _ _ _ HF')|].
      split; [exact (proj1 HSH') | intros r Hr; reflexivity].
    - apply (IHn R' m' X' pl' c' k' mx' mn' HF' HSH' ltac:(lia) (HB' ltac:(lia)) Ec' Hdl' Hl15' Hty'). }
  destruct (Sumbool.sumbool_of_bool ((k + 1 <? mx) && (c =? nl))) as [CC|CC]; rewrite CC.
  - apply andb_prop in CC. destruct CC as [C1 C2]. apply Z.ltb_lt in C1. apply Z.eqb_eq in C2.
    destruct (s2h_contA regs m1 m X mc n pl c k mx mn HF HSH Hmc ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) Hbufp Hdl C1 C2)
      as (Ra & Hmsa & HSHa & Hfra).
    destruct (LATCH Ra m X pl nl (k + 1) mx mn HF ltac:(rewrite <- C2; exact HSHa)
                ltac:(intros Hle; unfold SendTree6u_5.BND; rewrite <- C2; repeat split; try lia; exact Bcn) eq_refl Hdl Hl15 Hty)
      as (Rb & mb & Hmsb & HFb & HSKb & Hfrb).
    exists Rb, mb. split; [eapply mstepsF_trans; [exact Hmsa | exact Hmsb]|]. split; [exact HFb|].
    split; [exact HSKb | frc2 Hfrb Hfra].
  - assert (Hcase : mx <= k + 1 \/ c <> nl).
    { apply Bool.andb_false_iff in CC. destruct CC as [C1|C1]; [apply Z.ltb_ge in C1; lia | apply Z.eqb_neq in C1; lia]. }
    destruct (s2h_emitA regs m1 m X mc n pl c k mx mn HF HSH Hmc ltac:(lia) Bc Bk ltac:(lia) ltac:(lia) Hbufp Hdl Hcase)
      as (Rd & Hmsd & HSD & Hfrd).
    destruct (s2updA Rd m1 m X mc n pl c nl k mx mn HF HSD Hmc ltac:(lia) Bc ltac:(lia) Bk ltac:(lia) ltac:(lia) Bpl Hbufp Hty)
      as (Ru & mu & Hmsu & HFu & HSGu & Hfru).
    set (X' := ScanTree6u.sc_upd X mn c pl (k + 1)) in *.
    assert (HTL : arr_len (ds_bl_tree_fc X) = 39).
    { destruct HF as (HBx & _). destruct HBx as (_ & _ & HL & _). unfold tree_lens in HL. tauto. }
    pose proof (ScanTree6u.sc_upd_typed X mn c pl (k + 1) Hty HTL) as [Hty' HTL']. fold X' in Hty', HTL'.
    assert (Hdl' : forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X') i < 65536).
    { intros i Hi. change (ds_dyn_dtree_dl X') with (tree_dl X' TD). subst X'.
      rewrite ScanTree6u.sc_upd_tree_dl. apply Hdl; exact Hi. }
    assert (Hl15x : forall i, 0 <= i <= mc -> 0 <= Len X' TD i <= 15)
      by (intros i Hi; subst X'; rewrite ScanTree6u.sc_upd_Len; apply Hl15; exact Hi).
    assert (Enl' : nl = Len X' TD (n + 1)) by (subst X'; rewrite ScanTree6u.sc_upd_Len; reflexivity).
    rewrite SendTree6u_5.cnts_tree_counts. unfold SendTree6u_5.cnts in *; unfold TfA_11.STGT in *.
    destruct (Z.eqb_spec nl 0) as [E1|E1].
    + rewrite E1 in HSGu |- *.
      destruct (s2tzA Ru m1 mu X' mc n c (fiw_fi _ _ _ _ HFu) HSGu Hmc ltac:(lia) Bc Hbufp) as (Rt & Hmst & HSHt & Hfrt).
      destruct (LATCH Rt mu X' c 0 0 138 3 (fiw_fi _ _ _ _ HFu) HSHt
                  ltac:(intros Hle; unfold SendTree6u_5.BND, SendTree6u_5.cnts; cbn; repeat split; lia)
                  ltac:(rewrite <- Enl'; symmetry; exact E1) Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HFb & HSKb & Hfrb).
      exists Rb, mb. split.
      { eapply mstepsF_trans; [exact Hmsd|]. eapply mstepsF_trans; [exact Hmsu|].
        eapply mstepsF_trans; [exact Hmst | exact Hmsb]. }
      split; [exact (fiw_trans _ _ _ _ _ _ HFu HFb)|]. split; [exact HSKb|]. intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
    + destruct (s2tnzA Ru m1 mu X' mc n c nl (fiw_fi _ _ _ _ HFu) HSGu Hmc ltac:(lia) Bc ltac:(lia) Hbufp) as (Rt & Hmst & HSHt & Hfrt).
      unfold SendTree6u_1.cntsnz in HSHt. rewrite (Z.eqb_sym c nl) in HSHt.
      destruct (Z.eqb_spec nl c) as [E2|E2]; cbn [fst snd] in HSHt.
      * destruct (LATCH Rt mu X' c nl 0 6 3 (fiw_fi _ _ _ _ HFu) HSHt
                    ltac:(intros Hle; pose proof (Hl15 (n + 1) ltac:(lia)) as L15; unfold SendTree6u_5.BND, SendTree6u_5.cnts;
                          replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
                          rewrite E2, Z.eqb_refl; repeat split; lia)
                    Enl' Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HFb & HSKb & Hfrb).
        exists Rb, mb. split.
        { eapply mstepsF_trans; [exact Hmsd|]. eapply mstepsF_trans; [exact Hmsu|].
          eapply mstepsF_trans; [exact Hmst | exact Hmsb]. }
        split; [exact (fiw_trans _ _ _ _ _ _ HFu HFb)|]. split; [exact HSKb|]. intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
      * destruct (LATCH Rt mu X' c nl 0 7 4 (fiw_fi _ _ _ _ HFu) HSHt
                    ltac:(intros Hle; pose proof (Hl15 (n + 1) ltac:(lia)) as L15; unfold SendTree6u_5.BND, SendTree6u_5.cnts;
                          replace (nl =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
                          replace (nl =? c) with false by (symmetry; apply Z.eqb_neq; lia); repeat split; lia)
                    Enl' Hdl' Hl15x Hty') as (Rb & mb & Hmsb & HFb & HSKb & Hfrb).
        exists Rb, mb. split.
        { eapply mstepsF_trans; [exact Hmsd|]. eapply mstepsF_trans; [exact Hmsu|].
          eapply mstepsF_trans; [exact Hmst | exact Hmsb]. }
        split; [exact (fiw_trans _ _ _ _ _ _ HFu HFb)|]. split; [exact HSKb|]. intros r Hr. rewrite (Hfrb r Hr), (Hfrt r Hr), (Hfru r Hr). exact (Hfrd r Hr).
Qed.

End Walk.
End FXG.
