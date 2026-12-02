(*                           (                      ; planner               's written             , released by
                     ,                                       ): C5 DUA relabel of the UNREPLAYED 11-15 ASan text (tree
   a1) D17b/D6A/TfA_6.v:         's hand-over base (relabel_a1 + repath_a1, md5                                 ) below this header, with the
   SPEED edits of the note at its end. RETARGET: the pcs are `waddr! (AddrA.f_<function> + 0x..)` forms; no other image value in the text.
   Statements: the 11-15 statements with module paths renamed only.
   SPEED EDITION (    ; SUPERSEDES my plain edition         , whose SLOW row it answers): side_closer's
   alternatives in the order of the goals each closed in a profile build (9,7,4,10,11,3 first; under `solve` each
   alternative closes a goal or fails, so the same goals close). Statements unchanged. *)
(*                     (                    ): r2 port of         D17b/D6A/TfA_6.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; otherwise statements and proofs as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 6: detect_data_type's rest: the
   unrolled black list as the model's block_mask loop (dl1_blk), the white list (dyn_ltree[9] / [10] / [13].Freq:
   +0x398 .. +0x1aa8 (Z_TEXT) or the loop's head +0x1b40), and the loop over 32 .. 255 (+0x1b40, the twin of
   D6U/TFB6u_3's dstep / dloop): a nonzero byte goes to +0x1aa8, the end to +0x3a0 with x13 = 0. NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_3 TfA_4 TfA_5.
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
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | change (2 ^ 3) with 8 in *; zcond_close
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | sh_rd
            | sh_sep
            | symmetry; apply zw_u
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


Local Abbreviation DR := (TfA_4.DR p).
Local Abbreviation PRP := TfA_4.PRP.

(* the model: the unrolled black list is the block_mask loop, through the loop over an abstract byte test b (so that
   cbv computes the masks without touching the state) *)
Fixpoint dl1b (b : Z -> bool) (fuel : nat) (n bm : Z) : option Z :=
  match fuel with
  | O => None
  | Datatypes.S f => if n <=? 31 then if negb (Z.land bm 1 =? 0) && negb (b n) then Some Z_BINARY
                                      else dl1b b f (n + 1) (Z.shiftr bm 1)
                     else None
  end.

Lemma dl1b_eq : forall f s n bm, detect_loop1 f s n bm = dl1b (fun k => Freq s TL k =? 0) f n bm.
Proof. induction f as [|f IH]; intros s n bm; [reflexivity|]. cbn [detect_loop1 dl1b]. rewrite IH. reflexivity. Qed.

Definition blkb (b : Z -> bool) : bool :=
  negb (b 0) || negb (b 1) || negb (b 2) || negb (b 3) || negb (b 4) || negb (b 5) || negb (b 6)
  || negb (b 14) || negb (b 15) || negb (b 16) || negb (b 17) || negb (b 18) || negb (b 19) || negb (b 20)
  || negb (b 21) || negb (b 22) || negb (b 23) || negb (b 24) || negb (b 25) || negb (b 28) || negb (b 29)
  || negb (b 30) || negb (b 31).

Lemma dl1b_blk : forall b : Z -> bool, dl1b b 32 0 4093624447 = if blkb b then Some Z_BINARY else None.
Proof.
  intros b. unfold blkb. cbv.
  repeat (match goal with |- context [b ?n] => destruct (b n) end; cbv beta iota).
  all: reflexivity.
Qed.

Lemma dl1_blk : forall X, detect_loop1 32 X 0 4093624447 = if TfA_5.blk23 X then Some Z_BINARY else None.
Proof. intros X. rewrite dl1b_eq. exact (dl1b_blk (fun k => Freq X TL k =? 0)). Qed.
Local Ltac post_kd HR Hfr :=
  lazymatch goal with
  | H : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
      exists R; split; [exact H|]; split; [unfold TfA_3.KR; bt_regs_of HR Hfr|];
      split; [unfold TfA_4.DR; bt_regs_of HR Hfr|]
  end.

(* ---------------- the white list: +0x398 (jal) .. +0x1a54 .. ---------------- *)
Definition aC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0x1ae4)); (addr! (AddrA.f__tr_flush_block + 0x1b7c))] [].

Lemma allowA : forall regs m1 m X,
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  (forall n, 0 <= n < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) n < 65536) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x398)) : word) m s6a_rom)
           (mkst R (if TFB6u_3.dt2 X then ((waddr! (AddrA.f__tr_flush_block + 0x1ae4)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x1b7c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (TFB6u_3.dt2 X = false ->
        getr R 14 = zw (S + 340 + 4 * 0) /\ getr R 11 = zw (S + 340 + 4 * 0) /\ getr R 15 = zw (224 - 0))
    /\ (forall r : reg, reg_in r [11; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK HD Hbufp Hty. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ (Hty 9 ltac:(lia))) as Ev9.
  pose proof (CompressBlk6u_1.pb_small _ _ (Hty 10 ltac:(lia))) as Ev10.
  pose proof (CompressBlk6u_1.pb_small _ _ (Hty 13 ltac:(lia))) as Ev13.
  unfold TFB6u_3.dt2.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 9) 0) as [E9|E9]; cbn [negb orb].
  2:{ run aC 12%nat [false; true] [RVal (ELit 0); RVal (EApp1 0 (ELit 9))] PRP [S; last; len; bufp; SP; p_strm p] X.
      post_kd HR Hfr. split; [intros Hc; discriminate | bt_fr_weak Hfr]. }
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 10) 0) as [E10|E10]; cbn [negb orb].
  2:{ run aC 20%nat [false; false; false; true]
          [RVal (ELit 0); RVal (EApp1 0 (ELit 9)); RVal (ELit 0); RVal (EApp1 0 (ELit 10))] PRP
          [S; last; len; bufp; SP; p_strm p] X.
      post_kd HR Hfr. split; [intros Hc; discriminate | bt_fr_weak Hfr]. }
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) 13) 0) as [E13|E13]; cbn [negb orb].
  2:{ run aC 28%nat [false; false; false; false; false; false]
          [RVal (ELit 0); RVal (EApp1 0 (ELit 9)); RVal (ELit 0); RVal (EApp1 0 (ELit 10)); RVal (ELit 0);
           RVal (EApp1 0 (ELit 13))] PRP [S; last; len; bufp; SP; p_strm p] X.
      post_kd HR Hfr. split; [intros Hc; discriminate | bt_fr_weak Hfr]. }
  run aC 32%nat [false; false; false; false; false; true]
      [RVal (ELit 0); RVal (EApp1 0 (ELit 9)); RVal (ELit 0); RVal (EApp1 0 (ELit 10)); RVal (ELit 0);
       RVal (EApp1 0 (ELit 13))] PRP [S; last; len; bufp; SP; p_strm p] X.
  post_kd HR Hfr. split; [intros _; bt_regs_of HR Hfr | bt_fr_weak Hfr].
Qed.

(* ---------------- the loop over dyn_ltree[32 .. 255].Freq, +0x1b40 ---------------- *)
Definition lC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0x1ae4)); (addr! (AddrA.f__tr_flush_block + 0x1b7c));
   (addr! (AddrA.f__tr_flush_block + 0x3a0))] [].
Definition SLP : list (Z * expr) :=
  PRP ++ [(14, EAdd (EAdd (EVar 32) (ELit 340)) (EShl (EVar 38) 2)); (11, EAdd (EAdd (EVar 32) (ELit 340)) (EShl (EVar 38) 2));
          (15, ESub (ELit 224) (EVar 38))].

Lemma dstepA : forall regs m1 m X (i : Z),
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  0 <= i < 224 -> 0 <= arr_get (ds_dyn_ltree_fc X) (32 + i) < 65536 ->
  getr regs 14 = zw (S + 340 + 4 * i) -> getr regs 11 = zw (S + 340 + 4 * i) -> getr regs 15 = zw (224 - i) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1b7c)) : word) m s6a_rom)
           (mkst R (if negb (arr_get (ds_dyn_ltree_fc X) (32 + i) =? 0) then ((waddr! (AddrA.f__tr_flush_block + 0x1ae4)) : word)
                    else if i + 1 =? 224 then ((waddr! (AddrA.f__tr_flush_block + 0x3a0)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x1b7c)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (arr_get (ds_dyn_ltree_fc X) (32 + i) = 0 ->
        getr R 13 = zw 0 /\ getr R 14 = zw (S + 340 + 4 * (i + 1)) /\ getr R 11 = zw (S + 340 + 4 * (i + 1))
        /\ getr R 15 = zw (224 - (i + 1)))
    /\ (forall r : reg, reg_in r [11; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X i HF HK HD Hbufp Hi Hv P14 P11 P15. open_fi HF.
  pose proof HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2). pose proof HD as (D10 & D12).
  pose proof (tfa_strm HH) as (_ & Hps0 & Hps1 & _ & _ & _ & _ & _ & _ & HAT).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof (CompressBlk6u_1.pb_small _ _ Hv) as Ev.
  destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) (32 + i)) 0) as [E|E]; cbn [negb].
  - destruct (Z.eqb_spec (i + 1) 224) as [Ei|Ei].
    + run lC 20%nat [false; false; false] [RVal (ELit 0); RVal (EApp1 0 (EAdd (ELit 32) (EVar 38)))] SLP
          [S; last; len; bufp; SP; p_strm p; i] X.
      post_kd HR Hfr. split; [intros _; bt_regs_of HR Hfr | bt_fr_weak Hfr].
      all: cbn [TFB6u_1.tfF]; rewrite Ev, E; reflexivity.
    + run lC 20%nat [false; false; true] [RVal (ELit 0); RVal (EApp1 0 (EAdd (ELit 32) (EVar 38)))] SLP
          [S; last; len; bufp; SP; p_strm p; i] X.
      post_kd HR Hfr. split; [intros _; bt_regs_of HR Hfr | bt_fr_weak Hfr].
      all: cbn [TFB6u_1.tfF]; rewrite Ev, E; reflexivity.
  - run lC 20%nat [false; true] [RVal (ELit 0); RVal (EApp1 0 (EAdd (ELit 32) (EVar 38)))] SLP
        [S; last; len; bufp; SP; p_strm p; i] X.
    post_kd HR Hfr. split; [intros E'; exfalso; exact (E E') | bt_fr_weak Hfr].
Qed.

Lemma dloopA : forall k (i : Z) regs m1 m X,
  i + Z.of_nat k = 224 -> (1 <= k)%nat -> 0 <= i ->
  FI m1 m X -> KR regs -> DR regs -> 0 <= bufp < 2 ^ 64 ->
  (forall n, 0 <= n < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) n < 65536) ->
  getr regs 14 = zw (S + 340 + 4 * i) -> getr regs 11 = zw (S + 340 + 4 * i) -> getr regs 15 = zw (224 - i) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0x1b7c)) : word) m s6a_rom)
           (mkst R (if TFB6u_3.anynz X (32 + i) k then ((waddr! (AddrA.f__tr_flush_block + 0x1ae4)) : word)
                    else ((waddr! (AddrA.f__tr_flush_block + 0x3a0)) : word)) m s6a_rom)
    /\ KR R /\ DR R
    /\ (TFB6u_3.anynz X (32 + i) k = false -> getr R 13 = zw 0)
    /\ (forall r : reg, reg_in r [11; 13; 14; 15]%bv = false -> getr R r = getr regs r).
Proof.
  induction k as [|k IH]; intros i regs m1 m X Hik Hk Hi0 HF HK HD Hbufp Hty P14 P11 P15; [lia|].
  destruct (dstepA regs m1 m X i HF HK HD Hbufp ltac:(lia) (Hty (32 + i) ltac:(lia)) P14 P11 P15)
    as (R1 & Hms1 & HK1 & HD1 & HZ1 & Hfr1).
  cbn [TFB6u_3.anynz]. destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) (32 + i)) 0) as [E|E]; cbn [negb orb] in Hms1 |- *.
  - destruct (HZ1 E) as (Q13 & Q14 & Q11 & Q15).
    destruct k as [|k'].
    + replace (i + 1 =? 224) with true in Hms1 by (symmetry; apply Z.eqb_eq; lia). cbn [TFB6u_3.anynz].
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|]. split; [intros _; exact Q13 | exact Hfr1].
    + replace (i + 1 =? 224) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
      destruct (IH (i + 1) R1 m1 m X ltac:(lia) ltac:(lia) ltac:(lia) HF HK1 HD1 Hbufp Hty Q14 Q11 Q15)
        as (R2 & Hms2 & HK2 & HD2 & HZ2 & Hfr2).
      replace (32 + (i + 1)) with (32 + i + 1) in Hms2, HZ2 by lia.
      exists R2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact HD2|].
      split; [exact HZ2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HD1|]. split; [intros X0; discriminate | exact Hfr1].
Qed.

End Walk.
End FXG.
