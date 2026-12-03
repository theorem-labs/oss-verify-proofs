(*                     (                    ): r2 port of         D17b/D6A/TfA_15.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 15: the block sizes: opt_len += 3 (mb +
   1) + 14 stored, opt_lenb / static_lenb and the strategy (+0xb88 .. +0xc00, D6U/TFB6u_5's sz1_blk over X6of / OLB0),
   the level <= 0 entry (+0x440: both lenb = stored_len + 5), and the arm selection (+0xc00: stored at +0xc10, else
   bi_valid behind its shadow check, then static (+0xc4c) or dynamic (+0xd24)). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_1w TfA_3 TfA_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1 TFB6u_3 CompressBlk6u_1 TFB6u_5.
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
Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).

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

(*      speed edition (        's TfA_4 recipe, step 3; proof only): the alternative that closes most side goals of
   these walks is tried first; the alternatives are those of the plain edition *)
Local Ltac side_closer :=
  try solve [ intros; cbn [TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | cbn [TFB6u_1.tfF]; symex_read_auto
            | sh_rd
            | sh_sep
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symmetry; apply zw_u
            | cbn [TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia | reflexivity ] end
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


(* the sizes' registers: KR, max_blindex, static_lenb, opt_lenb *)
Definition ZR (R : bvmap 5 word) (mb slb olb0 : Z) : Prop :=
  KR R /\ getr R 15 = zw mb /\ getr R 11 = zw slb /\ getr R 12 = zw olb0.
Definition ZRP : list (Z * expr) := TfA_4.KPA ++ [(15, EVar 38); (11, EVar 39); (12, EVar 40)].

Definition zC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0xc00)); (addr! (AddrA.f__tr_flush_block + 0xc10));
   (addr! (AddrA.f__tr_flush_block + 0xc4c)); (addr! (AddrA.f__tr_flush_block + 0xd24))] [].

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 -, 38 mb, 39 opt_len / static_lenb, 40 static_len / opt_lenb,
   41 strategy / bi_valid *)
Definition zVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 1);
   (38%nat, 19); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 32)].

Local Ltac runz fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in zVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs zC fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(*      speed edition (        's TfA_4 recipe, step 2; proof only): runz_eng is runz without its closing match and
   runz_post is that match, applied by `all: runz_post.` right after each run, in the run's own focus *)
Local Ltac runz_eng fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in zVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs zC fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac runz_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).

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

Local Ltac szside EO ES mb X :=
  replace (mb * 2 ^ 1 + mb + ds_opt_len X + 27) with (ds_opt_len X + (mb * 2 ^ 1 + mb) + 27) by lia; rewrite <- ?EO, <- ?ES.

Local Ltac sz1_fin HF0 HB HRC MS :=
  lazymatch goal with
  | Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      lazymatch M with
      | wbytes ?M0 (zw ?a1) (Z_to_le_bytes 8 ?v1) =>
          rewrite (Z_to_le_bytes_eqm 8 v1 (wrap64 v1)) in Hms
            by (rewrite wrap64_mod; cbn [Z.of_nat Z.mul Pos.mul]; rewrite Z.mod_mod by lia; reflexivity);
          let H1 := fresh "HBR" in
          pose proof (BR_st_opt_len _ _ _ _ F mem0 S p PBL HLb (tfa_FS HH) M0 _ (wrap64 v1) HB) as H1;
          exists R, (wbytes M0 (zw a1) (Z_to_le_bytes 8 (wrap64 v1))); split; [exact Hms|]; clear Hms;
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
                   [ eapply BR_eqst; [exact H1|]; clear H1; unfold TFB6u_5.X6of; f_equal; f_equal; lia
                   | rod_t HRC MS | ag_t | gr_t ] | ]
      end
  end.

Local Ltac zreg HR Hfr EO ES mb X :=
  lazymatch goal with |- getr ?R ?r = _ =>
    tryif (rewrite (Hfr r) by reflexivity) then assumption
    else (let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal; try (szside EO ES mb X);
          first [reflexivity | lia | symmetry; exact ES | symmetry; exact EO])
  end.
Local Ltac zregs HR Hfr EO ES mb X :=
  split; [ unfold ZR; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|]; repeat split; zreg HR Hfr EO ES mb X
         | bt_fr_weak Hfr ].

Lemma sz1A : forall regs m1 m X mb,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 -> getr regs 15 = zw mb -> 0 <= mb <= 18 ->
  0 <= ds_opt_len X < 2 ^ 64 -> 0 <= ds_static_len X < 2 ^ 64 -> 0 <= ds_strategy X <= 4 ->
  let X6 := TFB6u_5.X6of X mb in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xb88)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0xc00)) : word) m' s6a_rom)
    /\ FIW m1 m m' X6 /\ ZR R mb (TFB6u_5.SLB X6) (TFB6u_5.OLB0 X6)
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mb HF HK Hbufp P15 Hmb Hol Hsl Hst. cbv zeta. pose proof HF as HF0.
  open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (dsl_opt_len _ _ _ _ _ _ _ _ Hsc) as Col. pose proof (dsl_static_len _ _ _ _ _ _ _ _ Hsc) as Csl.
  pose proof (dsl_strategy _ _ _ _ _ _ _ _ Hsc) as Cst.
  pose proof (TFB6u_5.OLB_eq X mb ltac:(lia) ltac:(lia)) as EO. pose proof (TFB6u_5.SLB_eq X mb) as ES.
  pose proof (TFB6u_5.OLB_range (TFB6u_5.X6of X mb)) as RO. pose proof (TFB6u_5.SLB_range (TFB6u_5.X6of X mb)) as RS.
  unfold TFB6u_5.OLB0. rewrite TFB6u_5.strategy_X6of. unfold Z_FIXED.
  destruct (Z.leb_spec (TFB6u_5.SLB (TFB6u_5.X6of X mb)) (TFB6u_5.OLB (TFB6u_5.X6of X mb))) as [C1|C1]; cbn [orb].
  - runz_eng 40%nat [false; false; true] [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 40)]
        (TfA_4.KPA ++ [(15, EVar 38)]) [S; last; len; bufp; SP; 0; mb; ds_opt_len X; ds_static_len X] X.
    all: runz_post.
    all: try (szside EO ES mb X; exact C1).
    sz1_fin HF0 HB HRC MS. zregs HR Hfr EO ES mb X.
  - destruct (Z.eqb_spec (ds_strategy X) 4) as [C2|C2].
    + runz_eng 50%nat [false; false; false; false; false]
          [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 41)]
          (TfA_4.KPA ++ [(15, EVar 38)]) [S; last; len; bufp; SP; 0; mb; ds_opt_len X; ds_static_len X; ds_strategy X] X.
      all: runz_post.
      all: try (szside EO ES mb X; lia).
      sz1_fin HF0 HB HRC MS. zregs HR Hfr EO ES mb X.
    + runz_eng 50%nat [false; false; false; false; true]
          [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (EVar 40); RVal (ELit 0); RVal (EVar 41)]
          (TfA_4.KPA ++ [(15, EVar 38)]) [S; last; len; bufp; SP; 0; mb; ds_opt_len X; ds_static_len X; ds_strategy X] X.
      all: runz_post.
      all: try (szside EO ES mb X; lia).
      sz1_fin HF0 HB HRC MS. zregs HR Hfr EO ES mb X.
Qed.


Definition SZPCA (sto sta : bool) : word :=
  if sto then ((waddr! (AddrA.f__tr_flush_block + 0xc10)) : word)
  else if sta then ((waddr! (AddrA.f__tr_flush_block + 0xc4c)) : word)
  else ((waddr! (AddrA.f__tr_flush_block + 0xd24)) : word).

Local Ltac zpost HR Hfr :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|];
      split; [unfold ZR; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|]; bt_regs_of HR Hfr|];
      split; [bt_reg1 HR Hfr|]
  end.

Lemma sz2A : forall regs m1 m X mb slb olb0,
  FI m1 m X -> ZR regs mb slb olb0 -> 0 <= bufp < 2 ^ 64 -> 0 <= mb <= 18 ->
  0 <= slb < 2 ^ 61 -> 0 <= olb0 < 2 ^ 61 -> 0 <= ds_bi_valid X <= 16 ->
  let sto := (len + 4 <=? olb0) && negb (bufp =? 0) in
  let sta := slb =? olb0 in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xc00)) : word) m s6a_rom)
           (mkst R (SZPCA sto sta) m s6a_rom)
    /\ ZR R mb slb olb0 /\ getr R 22 = zw (S + 5940)
    /\ (sto = false -> getr R 13 = zw (ds_bi_valid X) /\ getr R 16 = zw ((S + 5940) / 2 ^ 3 + 2147450880))
    /\ (forall r : reg, reg_in r [10; 13; 16; 22]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mb slb olb0 HF (HK & P15 & P11 & P12) Hbufp Hmb Hslb Holb Hbv. cbv zeta.
  open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (dsl_bi_valid _ _ _ _ _ _ _ _ Hsc) as Cbv.
  unfold SZPCA.
  destruct (Z.eqb_spec bufp 0) as [Eb|Eb]; cbn [negb andb].
  - rewrite Bool.andb_false_r.
    destruct (Z.eqb_spec slb olb0) as [Es|Es].
    + runz_eng 30%nat [true; false; false] [RVal (ELit 0); RVal (EVar 41)] ZRP
          [S; last; len; bufp; SP; 0; mb; slb; olb0; ds_bi_valid X] X.
      all: runz_post.
      zpost HR Hfr. split; [intros _; split; bt_reg1 HR Hfr | bt_fr_weak Hfr].
    + runz_eng 30%nat [true; false; true] [RVal (ELit 0); RVal (EVar 41)] ZRP
          [S; last; len; bufp; SP; 0; mb; slb; olb0; ds_bi_valid X] X.
      all: runz_post.
      zpost HR Hfr. split; [intros _; split; bt_reg1 HR Hfr | bt_fr_weak Hfr].
  - rewrite Bool.andb_true_r.
    destruct (Z.leb_spec (len + 4) olb0) as [Cl|Cl].
    + runz_eng 30%nat [false; false] NoReads ZRP [S; last; len; bufp; SP; 0; mb; slb; olb0] X.
      all: runz_post.
      zpost HR Hfr. split; [intros X0; discriminate | bt_fr_weak Hfr].
    + destruct (Z.eqb_spec slb olb0) as [Es|Es].
      * runz_eng 30%nat [false; true; false; false] [RVal (ELit 0); RVal (EVar 41)] ZRP
            [S; last; len; bufp; SP; 0; mb; slb; olb0; ds_bi_valid X] X.
        all: runz_post.
        zpost HR Hfr. split; [intros _; split; bt_reg1 HR Hfr | bt_fr_weak Hfr].
      * runz_eng 30%nat [false; true; false; true] [RVal (ELit 0); RVal (EVar 41)] ZRP
            [S; last; len; bufp; SP; 0; mb; slb; olb0; ds_bi_valid X] X.
        all: runz_post.
        zpost HR Hfr. split; [intros _; split; bt_reg1 HR Hfr | bt_fr_weak Hfr].
Qed.

(* +0x440, level <= 0: both block sizes are stored_len + 5 *)
Lemma lowA : forall regs m1 m X,
  FI m1 m X -> KR regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x440)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0xc00)) : word) m s6a_rom)
    /\ ZR R 0 (len + 5) (len + 5)
    /\ (forall r : reg, reg_in r [11; 12; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK Hbufp. open_fi HF. kd HK.
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  runz_eng 20%nat NoDirs NoReads TfA_4.KPA [S; last; len; bufp; SP] X.
  all: runz_post.
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|];
      split; [unfold ZR; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|]; bt_regs_of HR Hfr | bt_fr_weak Hfr]
  end.
Qed.

End Walk.
End FXG.
