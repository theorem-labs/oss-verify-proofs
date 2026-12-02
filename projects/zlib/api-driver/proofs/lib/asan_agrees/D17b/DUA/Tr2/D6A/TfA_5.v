(*                           (                      ; planner               's written             , released by
                     ,                                       ): C5 DUA relabel of the UNREPLAYED 11-15 ASan text (tree
   a1) D17b/D6A/TfA_5.v:         's hand-over base (relabel_a1 + repath_a1, md5                                 ) below this header, with the
   SPEED edits of the note at its end. RETARGET: the pcs are `waddr! (AddrA.f_<function> + 0x..)` forms; no other image value in the text.
   Statements: the 11-15 statements with module paths renamed only.
   SPEED EDITION (    ; SUPERSEDES my plain edition         , whose SLOW row it answers): (1) side_closer's
   alternatives in the order of the goals each closed in a profile build (9,7,4,10 first; under `solve` each
   alternative closes a goal or fails, so the same goals close); (2) each `destruct ..; [run A | run B]` is
   split into `destruct ..` `2: run B.` `1: run A.`, and `run` stops after the engine: its side closer is
   `all: run_post.` after each run (        's TfA_4 recipe, its tools                        /          ).
   Statements unchanged. *)
(*                     (                    ): r2 port of         D17b/D6A/TfA_5.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 5: the black-list        12 .. 22
   and their chain from +0xbc: some black-listed byte is nonzero (blk23) -> +0x39c (Z_BINARY), else +0x398 (the
   white list). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_3 TfA_4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1 TFB6u_3 CompressBlk6u_1.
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
  end.
Local Ltac run_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- context [mstepsF _ _ _ _] => idtac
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


Local Abbreviation DR := (TfA_4.DR p).
Local Abbreviation pC := TfA_4.pC.
Local Abbreviation PRP := TfA_4.PRP.

Local Ltac probe_post HR Hfr :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
      split; [unfold TfA_4.DR; bt_regs_of HR Hfr | bt_fr_weak Hfr]
  end.

Local Abbreviation probe0A_ := (TfA_4.probe0A F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_1 := (TfA_4.probeA_1 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_2 := (TfA_4.probeA_2 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_3 := (TfA_4.probeA_3 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_4 := (TfA_4.probeA_4 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_5 := (TfA_4.probeA_5 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_6 := (TfA_4.probeA_6 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_7 := (TfA_4.probeA_7 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_8 := (TfA_4.probeA_8 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_9 := (TfA_4.probeA_9 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_10 := (TfA_4.probeA_10 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).
Local Abbreviation probeA_11 := (TfA_4.probeA_11 F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB HH).

Lemma probeA_12 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 19 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x238)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 19 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x258)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 19) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 19))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 19))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_13 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 20 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x258)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 20 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x278)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 20) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 20))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 20))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_14 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 21 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x278)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 21 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x298)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 21) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 21))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 21))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_15 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 22 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x298)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 22 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x2b8)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 22) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 22))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 22))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_16 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 23 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x2b8)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 23 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x2d8)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 23) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 23))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 23))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_17 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 24 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x2d8)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 24 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x2f8)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 24) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 24))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 24))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_18 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 25 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x2f8)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 25 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x318)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 25) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 25))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 25))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_19 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 28 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x318)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 28 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x338)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 28) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 28))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 28))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_20 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 29 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x338)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 29 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x358)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 29) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 29))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 29))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_21 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 30 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x358)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 30 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x378)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 30) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 30))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 30))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.

Lemma probeA_22 : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= arr_get (ds_dyn_ltree_fc X) 31 < 65536 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x378)) : word) m s6a_rom)
           (mkst R (if arr_get (ds_dyn_ltree_fc X) 31 =? 0 then ((waddr! (AddrA.f__tr_flush_block + 0x398)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hty) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 31) 0) as [E|E].
  2: run pC 12%nat [true; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 31))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  1: run pC 12%nat [true; false] [RVal (ELit 0); RVal (EApp1 0 (ELit 31))] PRP [S; last; len; bufp; SP; p_strm p] X.
  all: run_post.
  all: probe_post HR Hfr.
Qed.


(* some black-listed byte occurs *)
Definition blk23 (X : deflate_state) : bool :=
  negb (arr_get (ds_dyn_ltree_fc X) 0 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 1 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 2 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 3 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 4 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 5 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 6 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 14 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 15 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 16 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 17 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 18 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 19 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 20 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 21 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 22 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 23 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 24 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 25 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 28 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 29 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 30 =? 0) || negb (arr_get (ds_dyn_ltree_fc X) 31 =? 0).

Lemma probesA : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  (forall n, 0 <= n < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) n < 65536) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xbc)) : word) m s6a_rom)
           (mkst R (if blk23 X then ((waddr! (AddrA.f__tr_flush_block + 0x39c)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x398)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. unfold blk23.
  (* each        the next one when its byte is 0, else the exit with the run so far *)
  assert (EXIT : forall R0 (pc : word),
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xbc)) : word) m s6a_rom) (mkst R0 pc m s6a_rom) ->
    KR R0 -> DR R0 -> (forall r : reg, reg_in r [11; 13]%bv = false -> getr R0 r = getr regs r) ->
    exists R, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xbc)) : word) m s6a_rom) (mkst R pc m s6a_rom)
      /\ KR R /\ DR R /\ (forall r : reg, reg_in r [11; 13]%bv = false -> getr R r = getr regs r)).
  { intros R0 pc H0 K0 D0 F0. exists R0. split; [exact H0|]. split; [exact K0|]. split; [exact D0 | exact F0]. }
  destruct (probe0A_ regs m1 m X HF HK HD Hbufp (Hty 0 ltac:(lia))) as (R0 & H0 & K0 & D0 & F0).
  destruct (arr_get (ds_dyn_ltree_fc X) 0 =? 0) eqn:E0; try rewrite E0 in H0; cbn [negb orb];
    [|exact (EXIT R0 _ H0 K0 D0 F0)].
  destruct (probeA_1 R0 m1 m X HF K0 D0 Hbufp (Hty 1 ltac:(lia))) as (R1 & H1x & K1 & D1 & F1x).
  pose proof (mstepsF_trans _ _ _ _ _ H0 H1x) as H1. clear H0 H1x.
  assert (F1 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R1 r = getr regs r)
    by (intros r Hr; rewrite (F1x r Hr); exact (F0 r Hr)). clear F0 F1x.
  destruct (arr_get (ds_dyn_ltree_fc X) 1 =? 0) eqn:E1; try rewrite E1 in H1; cbn [negb orb];
    [|exact (EXIT R1 _ H1 K1 D1 F1)].
  destruct (probeA_2 R1 m1 m X HF K1 D1 Hbufp (Hty 2 ltac:(lia))) as (R2 & H2x & K2 & D2 & F2x).
  pose proof (mstepsF_trans _ _ _ _ _ H1 H2x) as H2. clear H1 H2x.
  assert (F2 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R2 r = getr regs r)
    by (intros r Hr; rewrite (F2x r Hr); exact (F1 r Hr)). clear F1 F2x.
  destruct (arr_get (ds_dyn_ltree_fc X) 2 =? 0) eqn:E2; try rewrite E2 in H2; cbn [negb orb];
    [|exact (EXIT R2 _ H2 K2 D2 F2)].
  destruct (probeA_3 R2 m1 m X HF K2 D2 Hbufp (Hty 3 ltac:(lia))) as (R3 & H3x & K3 & D3 & F3x).
  pose proof (mstepsF_trans _ _ _ _ _ H2 H3x) as H3. clear H2 H3x.
  assert (F3 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R3 r = getr regs r)
    by (intros r Hr; rewrite (F3x r Hr); exact (F2 r Hr)). clear F2 F3x.
  destruct (arr_get (ds_dyn_ltree_fc X) 3 =? 0) eqn:E3; try rewrite E3 in H3; cbn [negb orb];
    [|exact (EXIT R3 _ H3 K3 D3 F3)].
  destruct (probeA_4 R3 m1 m X HF K3 D3 Hbufp (Hty 4 ltac:(lia))) as (R4 & H4x & K4 & D4 & F4x).
  pose proof (mstepsF_trans _ _ _ _ _ H3 H4x) as H4. clear H3 H4x.
  assert (F4 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R4 r = getr regs r)
    by (intros r Hr; rewrite (F4x r Hr); exact (F3 r Hr)). clear F3 F4x.
  destruct (arr_get (ds_dyn_ltree_fc X) 4 =? 0) eqn:E4; try rewrite E4 in H4; cbn [negb orb];
    [|exact (EXIT R4 _ H4 K4 D4 F4)].
  destruct (probeA_5 R4 m1 m X HF K4 D4 Hbufp (Hty 5 ltac:(lia))) as (R5 & H5x & K5 & D5 & F5x).
  pose proof (mstepsF_trans _ _ _ _ _ H4 H5x) as H5. clear H4 H5x.
  assert (F5 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R5 r = getr regs r)
    by (intros r Hr; rewrite (F5x r Hr); exact (F4 r Hr)). clear F4 F5x.
  destruct (arr_get (ds_dyn_ltree_fc X) 5 =? 0) eqn:E5; try rewrite E5 in H5; cbn [negb orb];
    [|exact (EXIT R5 _ H5 K5 D5 F5)].
  destruct (probeA_6 R5 m1 m X HF K5 D5 Hbufp (Hty 6 ltac:(lia))) as (R6 & H6x & K6 & D6 & F6x).
  pose proof (mstepsF_trans _ _ _ _ _ H5 H6x) as H6. clear H5 H6x.
  assert (F6 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R6 r = getr regs r)
    by (intros r Hr; rewrite (F6x r Hr); exact (F5 r Hr)). clear F5 F6x.
  destruct (arr_get (ds_dyn_ltree_fc X) 6 =? 0) eqn:E6; try rewrite E6 in H6; cbn [negb orb];
    [|exact (EXIT R6 _ H6 K6 D6 F6)].
  destruct (probeA_7 R6 m1 m X HF K6 D6 Hbufp (Hty 14 ltac:(lia))) as (R7 & H7x & K7 & D7 & F7x).
  pose proof (mstepsF_trans _ _ _ _ _ H6 H7x) as H7. clear H6 H7x.
  assert (F7 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R7 r = getr regs r)
    by (intros r Hr; rewrite (F7x r Hr); exact (F6 r Hr)). clear F6 F7x.
  destruct (arr_get (ds_dyn_ltree_fc X) 14 =? 0) eqn:E7; try rewrite E7 in H7; cbn [negb orb];
    [|exact (EXIT R7 _ H7 K7 D7 F7)].
  destruct (probeA_8 R7 m1 m X HF K7 D7 Hbufp (Hty 15 ltac:(lia))) as (R8 & H8x & K8 & D8 & F8x).
  pose proof (mstepsF_trans _ _ _ _ _ H7 H8x) as H8. clear H7 H8x.
  assert (F8 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R8 r = getr regs r)
    by (intros r Hr; rewrite (F8x r Hr); exact (F7 r Hr)). clear F7 F8x.
  destruct (arr_get (ds_dyn_ltree_fc X) 15 =? 0) eqn:E8; try rewrite E8 in H8; cbn [negb orb];
    [|exact (EXIT R8 _ H8 K8 D8 F8)].
  destruct (probeA_9 R8 m1 m X HF K8 D8 Hbufp (Hty 16 ltac:(lia))) as (R9 & H9x & K9 & D9 & F9x).
  pose proof (mstepsF_trans _ _ _ _ _ H8 H9x) as H9. clear H8 H9x.
  assert (F9 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R9 r = getr regs r)
    by (intros r Hr; rewrite (F9x r Hr); exact (F8 r Hr)). clear F8 F9x.
  destruct (arr_get (ds_dyn_ltree_fc X) 16 =? 0) eqn:E9; try rewrite E9 in H9; cbn [negb orb];
    [|exact (EXIT R9 _ H9 K9 D9 F9)].
  destruct (probeA_10 R9 m1 m X HF K9 D9 Hbufp (Hty 17 ltac:(lia))) as (R10 & H10x & K10 & D10 & F10x).
  pose proof (mstepsF_trans _ _ _ _ _ H9 H10x) as H10. clear H9 H10x.
  assert (F10 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R10 r = getr regs r)
    by (intros r Hr; rewrite (F10x r Hr); exact (F9 r Hr)). clear F9 F10x.
  destruct (arr_get (ds_dyn_ltree_fc X) 17 =? 0) eqn:E10; try rewrite E10 in H10; cbn [negb orb];
    [|exact (EXIT R10 _ H10 K10 D10 F10)].
  destruct (probeA_11 R10 m1 m X HF K10 D10 Hbufp (Hty 18 ltac:(lia))) as (R11 & H11x & K11 & D11 & F11x).
  pose proof (mstepsF_trans _ _ _ _ _ H10 H11x) as H11. clear H10 H11x.
  assert (F11 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R11 r = getr regs r)
    by (intros r Hr; rewrite (F11x r Hr); exact (F10 r Hr)). clear F10 F11x.
  destruct (arr_get (ds_dyn_ltree_fc X) 18 =? 0) eqn:E11; try rewrite E11 in H11; cbn [negb orb];
    [|exact (EXIT R11 _ H11 K11 D11 F11)].
  destruct (probeA_12 R11 m1 m X HF K11 D11 Hbufp (Hty 19 ltac:(lia))) as (R12 & H12x & K12 & D12 & F12x).
  pose proof (mstepsF_trans _ _ _ _ _ H11 H12x) as H12. clear H11 H12x.
  assert (F12 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R12 r = getr regs r)
    by (intros r Hr; rewrite (F12x r Hr); exact (F11 r Hr)). clear F11 F12x.
  destruct (arr_get (ds_dyn_ltree_fc X) 19 =? 0) eqn:E12; try rewrite E12 in H12; cbn [negb orb];
    [|exact (EXIT R12 _ H12 K12 D12 F12)].
  destruct (probeA_13 R12 m1 m X HF K12 D12 Hbufp (Hty 20 ltac:(lia))) as (R13 & H13x & K13 & D13 & F13x).
  pose proof (mstepsF_trans _ _ _ _ _ H12 H13x) as H13. clear H12 H13x.
  assert (F13 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R13 r = getr regs r)
    by (intros r Hr; rewrite (F13x r Hr); exact (F12 r Hr)). clear F12 F13x.
  destruct (arr_get (ds_dyn_ltree_fc X) 20 =? 0) eqn:E13; try rewrite E13 in H13; cbn [negb orb];
    [|exact (EXIT R13 _ H13 K13 D13 F13)].
  destruct (probeA_14 R13 m1 m X HF K13 D13 Hbufp (Hty 21 ltac:(lia))) as (R14 & H14x & K14 & D14 & F14x).
  pose proof (mstepsF_trans _ _ _ _ _ H13 H14x) as H14. clear H13 H14x.
  assert (F14 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R14 r = getr regs r)
    by (intros r Hr; rewrite (F14x r Hr); exact (F13 r Hr)). clear F13 F14x.
  destruct (arr_get (ds_dyn_ltree_fc X) 21 =? 0) eqn:E14; try rewrite E14 in H14; cbn [negb orb];
    [|exact (EXIT R14 _ H14 K14 D14 F14)].
  destruct (probeA_15 R14 m1 m X HF K14 D14 Hbufp (Hty 22 ltac:(lia))) as (R15 & H15x & K15 & D15 & F15x).
  pose proof (mstepsF_trans _ _ _ _ _ H14 H15x) as H15. clear H14 H15x.
  assert (F15 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R15 r = getr regs r)
    by (intros r Hr; rewrite (F15x r Hr); exact (F14 r Hr)). clear F14 F15x.
  destruct (arr_get (ds_dyn_ltree_fc X) 22 =? 0) eqn:E15; try rewrite E15 in H15; cbn [negb orb];
    [|exact (EXIT R15 _ H15 K15 D15 F15)].
  destruct (probeA_16 R15 m1 m X HF K15 D15 Hbufp (Hty 23 ltac:(lia))) as (R16 & H16x & K16 & D16 & F16x).
  pose proof (mstepsF_trans _ _ _ _ _ H15 H16x) as H16. clear H15 H16x.
  assert (F16 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R16 r = getr regs r)
    by (intros r Hr; rewrite (F16x r Hr); exact (F15 r Hr)). clear F15 F16x.
  destruct (arr_get (ds_dyn_ltree_fc X) 23 =? 0) eqn:E16; try rewrite E16 in H16; cbn [negb orb];
    [|exact (EXIT R16 _ H16 K16 D16 F16)].
  destruct (probeA_17 R16 m1 m X HF K16 D16 Hbufp (Hty 24 ltac:(lia))) as (R17 & H17x & K17 & D17 & F17x).
  pose proof (mstepsF_trans _ _ _ _ _ H16 H17x) as H17. clear H16 H17x.
  assert (F17 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R17 r = getr regs r)
    by (intros r Hr; rewrite (F17x r Hr); exact (F16 r Hr)). clear F16 F17x.
  destruct (arr_get (ds_dyn_ltree_fc X) 24 =? 0) eqn:E17; try rewrite E17 in H17; cbn [negb orb];
    [|exact (EXIT R17 _ H17 K17 D17 F17)].
  destruct (probeA_18 R17 m1 m X HF K17 D17 Hbufp (Hty 25 ltac:(lia))) as (R18 & H18x & K18 & D18 & F18x).
  pose proof (mstepsF_trans _ _ _ _ _ H17 H18x) as H18. clear H17 H18x.
  assert (F18 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R18 r = getr regs r)
    by (intros r Hr; rewrite (F18x r Hr); exact (F17 r Hr)). clear F17 F18x.
  destruct (arr_get (ds_dyn_ltree_fc X) 25 =? 0) eqn:E18; try rewrite E18 in H18; cbn [negb orb];
    [|exact (EXIT R18 _ H18 K18 D18 F18)].
  destruct (probeA_19 R18 m1 m X HF K18 D18 Hbufp (Hty 28 ltac:(lia))) as (R19 & H19x & K19 & D19 & F19x).
  pose proof (mstepsF_trans _ _ _ _ _ H18 H19x) as H19. clear H18 H19x.
  assert (F19 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R19 r = getr regs r)
    by (intros r Hr; rewrite (F19x r Hr); exact (F18 r Hr)). clear F18 F19x.
  destruct (arr_get (ds_dyn_ltree_fc X) 28 =? 0) eqn:E19; try rewrite E19 in H19; cbn [negb orb];
    [|exact (EXIT R19 _ H19 K19 D19 F19)].
  destruct (probeA_20 R19 m1 m X HF K19 D19 Hbufp (Hty 29 ltac:(lia))) as (R20 & H20x & K20 & D20 & F20x).
  pose proof (mstepsF_trans _ _ _ _ _ H19 H20x) as H20. clear H19 H20x.
  assert (F20 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R20 r = getr regs r)
    by (intros r Hr; rewrite (F20x r Hr); exact (F19 r Hr)). clear F19 F20x.
  destruct (arr_get (ds_dyn_ltree_fc X) 29 =? 0) eqn:E20; try rewrite E20 in H20; cbn [negb orb];
    [|exact (EXIT R20 _ H20 K20 D20 F20)].
  destruct (probeA_21 R20 m1 m X HF K20 D20 Hbufp (Hty 30 ltac:(lia))) as (R21 & H21x & K21 & D21 & F21x).
  pose proof (mstepsF_trans _ _ _ _ _ H20 H21x) as H21. clear H20 H21x.
  assert (F21 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R21 r = getr regs r)
    by (intros r Hr; rewrite (F21x r Hr); exact (F20 r Hr)). clear F20 F21x.
  destruct (arr_get (ds_dyn_ltree_fc X) 30 =? 0) eqn:E21; try rewrite E21 in H21; cbn [negb orb];
    [|exact (EXIT R21 _ H21 K21 D21 F21)].
  destruct (probeA_22 R21 m1 m X HF K21 D21 Hbufp (Hty 31 ltac:(lia))) as (R22 & H22x & K22 & D22 & F22x).
  pose proof (mstepsF_trans _ _ _ _ _ H21 H22x) as H22. clear H21 H22x.
  assert (F22 : forall r : reg, reg_in r [11; 13]%bv = false -> getr R22 r = getr regs r)
    by (intros r Hr; rewrite (F22x r Hr); exact (F21 r Hr)). clear F21 F22x.
  destruct (arr_get (ds_dyn_ltree_fc X) 31 =? 0) eqn:E22; try rewrite E22 in H22; cbn [negb orb];
    [|exact (EXIT R22 _ H22 K22 D22 F22)].
  exact (EXIT R22 _ H22 K22 D22 F22).
Qed.

End Walk.
End FXG.
