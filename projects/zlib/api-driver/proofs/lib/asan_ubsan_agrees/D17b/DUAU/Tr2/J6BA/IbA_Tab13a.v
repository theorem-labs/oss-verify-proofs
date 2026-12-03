




(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                 inflate_table(CODES) over the walk's
   relation. From the call site (ttr at tab_C, +0xb54: the three state stores next / lencode / lenbits and their shadow
   addresses' frame temporaries 8 / 344 / 336), the call through IbA_TabIa.itcall_ib, and the return (+0xbd4): built,
   on to CODELENS' loop head (clr at tab_L, +0xd64, have = 0 stored); not built, the msg, mode = BAD, the dispatch.
   zlib 1.4 (                       ): the call site is +0xae0, the return +0xb64, the loop head +0xd6c (reached
   through +0xd68, `mv s10,s6`); the call leaves s10 = in() and s4 = nlen's shadow address; put stays in frame 296. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabMa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabM3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab10a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab9a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab11a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_Tab12a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabFa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabIa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_FrSa.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac sp_has_dn P := lazymatch P with | _ \/ _ => idtac | ~ _ => idtac | ?A /\ ?B => first [ sp_has_dn A | sp_has_dn B ] end.
Local Ltac sp_dhide := repeat match goal with H : ?P |- _ => sp_has_dn P; change (id P) in H end.
Local Ltac sp_dshow := repeat match goal with H : id ?P |- _ => change P in H end.
Local Ltac sp_dstg tac := first [ solve [ tac ] | match goal with H : id ?P |- _ => change P in H; solve [ tac ] end
                                | solve [ sp_dshow; tac ] ].
Local Ltac sp_lia := sp_dhide; sp_dstg ltac:(lia).
Local Ltac sp_len := first [ solve [ rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ];
                                     sp_lia ] | tb_len ].
Local Strategy opaque [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Inftrees.inflate_table].

(** a cell over memories that agree on its bytes *)
Lemma cell_eq_on : forall (M M' : word -> option byte) (a : Z) (k : nat) (x : Z),
  0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
  (forall y : word, a <= bv_unsigned y < a + Z.of_nat k -> M' y = M y) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a k x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' a k x.
Proof.
  intros M M' a k x Ha Hak Heq Hc. unfold cell in *. destruct k as [|k']; [exact Hc|]. rewrite <- Hc.
  apply rdn_ext; rewrite u_zw_small by lia; [lia|]. intros y Hy. apply Heq. lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Codes.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibcv.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibctx v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbFp6a.IBFP v RNG.
  Variable HP : (word -> option byte) -> Prop.
  Hypothesis HP_mf : forall M M', HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ib_mframe v M M' -> HP M'.
  Context {SCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges}.
  Hypothesis ITC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabIa.itcall_ib v HP RNG SCR.
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_S v).
  Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_ZP v).

  (* a store into [S + 120, S + 168) (lencode .. distbits, the counters, next) while the mode is not LEN *)
  Lemma sf_wtab : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (M : word -> option byte) (a : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_sfields v s M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN -> S + 120 <= a -> a + Z.of_nat (length bs) <= S + 168 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_sfields v s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros s M a bs SF Hm H1 H2.
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_W v C) as (CW1 & CW2 & CW3).
    pose proof (bx_d_SW v C) as DSW.
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    unfold ib_sfields.
    split; [apply cell_write_other; [exact Smode | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Slast | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Sws | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Swh | ..]; tb_zl|].
    split; [apply cell_write_other; [exact Swp | ..]; tb_zl|].
    split; [apply cells_write_other; [exact Swin | ..]; tb_zl|].
    split; [intros Hm'; contradiction|].
    apply (ibarrs_wbytes v); [lia | lia | lia | lia | lia | lia | exact Sarrs].
  Qed.

  (* the state block facts for a state that differs only in fields they do not read while the mode is not LEN *)
  Lemma sf_same_nolen : forall (s s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_sfields v s M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_last s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbMem6a.ib_sfields v s' M.
  Proof using.
    intros s s' M (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs) Em Hm El Ews Ewh Ewin Elen Ewk Ecd Ewn Esn.
    unfold ib_sfields. rewrite Em, El, Ews, Ewh, Ewin.
    split; [exact Smode|]. split; [exact Slast|]. split; [exact Sws|]. split; [exact Swh|]. split; [exact Swp|].
    split; [exact Swin|]. split; [intros Hm'; contradiction|].
    exact (ibarrs_same v s s' M Elen Ewk Ecd Ewn Esn Sarrs).
  Qed.

  Lemma ibmem_stab_a : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (a : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w b)) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN -> S + 120 <= a -> a + Z.of_nat (length bs) <= S + 168 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros b I0 M a bs HM Hm H1 H2.
    pose proof (ibmem_sw1 v C b (b_w b) I0 M a bs HM ltac:(lia) ltac:(lia)
                  (sf_wtab _ _ a bs (ibmem_sf v b I0 M HM) Hm H1 H2) eq_refl eq_refl eq_refl eq_refl) as H.
    rewrite bset_w_self in H. exact H.
  Qed.

  (** the CODES call site's frame temporaries: the shadow addresses of next, lencode and lenbits *)
  (* BOTH (b3, IbA_Tab5a.tab_call_codes): the three shadow addresses go to frames 8 / 272 / 264 *)
  Definition tfr2 (M : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 8) 8 ((S + 160) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 120) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 264) 8 ((S + 136) / 2 ^ 3 + 2147450880).

  Lemma tfr2_w : forall (M : word -> option byte) (a : Z) (bs : list byte),
    tfr2 M -> 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
    (a + Z.of_nat (length bs) <= FA + 8 \/ FA + 16 <= a) ->
    (a + Z.of_nat (length bs) <= FA + 264 \/ FA + 280 <= a) -> tfr2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof using C.
    intros M a bs (T8 & T272 & T264) H1 H2 H3 H4.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    split; [|split]; apply cell_write_other; first [eassumption | tb_zl].
  Qed.

  (** CODELENS' loop head (BOTH: + 0xde4): the CODES table built, have = 0. BOTH (b3): t1 (tkeep's x6) is
      caller-saved and lost at the call, so what is kept is tkeepc = tkeep without x6; the return path sets a7 / t3
      again and leaves t4 / t5 / t6 = the shadow addresses of have / lencode / lenbits *)
  Definition tkeepc (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 27 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 120) 3)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tfr v M /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r < 2 ^ 63
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 328) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r)
    /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r < 64 /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r
    /\ (forall j, 0 <= j < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r + j) < 256).

  Definition clr (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    let s := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v bx I0 M /\ HP M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBFIX v R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab8a.IBVARS3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) R /\ tkeepc (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx) R M /\ tfr2 M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tcells v s M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_NF v + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 156) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 120) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 136) / 2 ^ 3 + 2147450880)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 120) 8 (S + 1384) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CDyn 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 136) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 160) 8 (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_next s)
    /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 15 /\ 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_next s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InftreesCoverage.it_room OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODES /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE
    /\ 257 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen s <= 286 /\ 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist s <= 30.

  Definition tab_okw (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itw w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itw w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr w))) 0).
  Definition tab_badw2 (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itw w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr w)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_msg (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_c w) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.MSG_invalid_code_lengths_set))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itw w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr w))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD).

  Lemma ret_tabT : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_T).
  Proof using. unfold tab_T, ret_ok, v_jalr, jalr_tgtZ. apply bv_eq. vm_compute. reflexivity. Qed.


  (** what the call site and the call leave at CODES' return (+0xbd4) *)
  Definition tcall_post (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                        (R2 : bvmap 5 word) (M2 : word -> option byte) : Prop :=
    let w := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx in let r := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr w in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r = 0 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r = 1 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r = -1)
    /\ (forall q : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabIa.it_clob_ib = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [1; 10; 11; 12; 13; 14; 15; 18]%bv = false ->
                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R2 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 148)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl r)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work r)))) I0 M2
    /\ HP M2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (S + 160) 8 (S + 1384 + 4 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (S + 136) 4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits r)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret r = 0 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits r <= 15 /\ 0 + 2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table r <= 0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InftreesCoverage.it_room OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CODES)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (S + 120) 8 (S + 1384) /\ tfr2 M2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab9a.tfr v M2
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 328) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.bc_W v + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w))
    /\ (forall a x, S + 144 <= a -> a + 4 <= S + 160 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a 4 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 a 4 x).

  (** the call site and the call *)
  Lemma tab_codes_call : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab11a.ttr v bx I0 R M -> HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
    exists R2 M2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_T) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ tcall_post bx I0 R M R2 M2.
  Proof using C FP HP_mf ITC.
    fp_ctx v C RNG FP.
    intros bx I0 R M (HM & HF & HV & HK & HT & H19h & HL7 & G24) HPM Hmode.
    pose proof HK as (K22 & K27 & K19 & KL & KT & Klf & KP & Kb & Kh & Kin).
    pose proof KT as (T88 & T56 & T176 & T112).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM) as Hfr.
    pose proof (bm_sh _ _ _ _ HM) as (_ & _ & ZS & _).
    set (w := b_w bx) in *.
    (* BOTH (b3): the setup reads s3 (tkeep's x19) and the arm's spill in frame 112 (tfr's fourth cell) *)
    destruct (tab_call_codes RNG M R FA S (bc_sp v - FA) F9 ltac:(rewrite <- Z.shiftr_div_pow2 by lia; exact K19)
                G24 F23 ltac:(lia) Fa2 ltac:(lia) CS3 DS
                Am_S Am_F ltac:(lia) ZS ltac:(tb_fs) ltac:(tb_fs) ltac:(tb_fs) ltac:(tb_fs)
                ltac:(rewrite <- Z.shiftr_div_pow2 by lia; exact T112) ltac:(tb_fs) ltac:(tb_fs)
                ltac:(intros y Hy; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros y Hy; apply (bm_map_f _ _ _ _ HM); lia)
                ltac:(intros y Hy; apply (bm_map_S _ _ _ _ HM); lia) FpF FpS FpSs)
      as (R1 & MS1 & R1_10 & R1_11 & R1_12 & R1_13 & R1_14 & R1_15 & R1_1 & R1_18 & FR1).
    assert (Hm' : is_mode (w_s w) <> LEN) by (rewrite Hmode; unfold TABLE, LEN; lia).
    pose proof (ibmem_ftmp v C bx I0 M 8 (Z_to_le_bytes 8 ((S + 160) / 2 ^ 3 + 2147450880)) HM ltac:(lia) ltac:(tb_len)
                  ltac:(left; tb_len) ltac:(tb_nfs)) as H1.
    pose proof (ibmem_stab_a bx I0 _ (S + 160) (Z_to_le_bytes 8 (S + 1384)) H1 Hm' ltac:(lia) ltac:(tb_len)) as H2.
    pose proof (ibmem_ftmp v C bx I0 _ 272 (Z_to_le_bytes 8 ((S + 120) / 2 ^ 3 + 2147450880)) H2 ltac:(lia)
                  ltac:(tb_len) ltac:(left; tb_len) ltac:(tb_nfs)) as H3.
    pose proof (ibmem_stab_a bx I0 _ (S + 120) (Z_to_le_bytes 8 (S + 1384)) H3 Hm' ltac:(lia) ltac:(tb_len)) as H4.
    pose proof (ibmem_ftmp v C bx I0 _ 264 (Z_to_le_bytes 8 ((S + 136) / 2 ^ 3 + 2147450880)) H4 ltac:(lia)
                  ltac:(tb_len) ltac:(left; tb_len) ltac:(tb_nfs)) as H5.
    pose proof (ibmem_stab_a bx I0 _ (S + 136) (Z_to_le_bytes 4 7) H5 Hm' ltac:(lia) ltac:(tb_len)) as HM1.
    set (M1 := wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M (zw (FA + 8))
                                                                (Z_to_le_bytes 8 ((S + 160) / 2 ^ 3 + 2147450880)))
                                                        (zw (S + 160)) (Z_to_le_bytes 8 (S + 1384)))
                                                (zw (FA + 272)) (Z_to_le_bytes 8 ((S + 120) / 2 ^ 3 + 2147450880)))
                                        (zw (S + 120)) (Z_to_le_bytes 8 (S + 1384)))
                                (zw (FA + 264)) (Z_to_le_bytes 8 ((S + 136) / 2 ^ 3 + 2147450880)))
                        (zw (S + 136)) (Z_to_le_bytes 4 7)) in *.
    assert (MF1 : ib_mframe v M M1) by (subst M1; tb_mfo 3; tb_mfo 0; tb_mfo 3; tb_mfo 0; tb_mfo 3; tb_mfw 0).
    assert (CK1 : forall a k x, (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                    (a + Z.of_nat k <= FA + 8 \/ FA + 16 <= a) -> (a + Z.of_nat k <= FA + 264 \/ FA + 280 <= a) ->
                    (a + Z.of_nat k <= S + 120 \/ S + 128 <= a) -> (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                    (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    cell s6a_segs M a k x -> cell s6a_segs M1 a k x).
    { intros a k x Ha D1 D2 D3 D4 D5 Cx. subst M1.
      apply cell_write_other; [| sp_len ..].
      apply cell_write_other; [| sp_len ..].
      apply cell_write_other; [| sp_len ..].
      apply cell_write_other; [| sp_len ..].
      apply cell_write_other; [| sp_len ..].
      apply cell_write_other; [| sp_len ..].
      exact Cx. }
    assert (TF2 : tfr2 M1).
    { subst M1. split; [|split]; repeat (apply cell_write_other; [| tb_len ..]); apply cell_write_same; lia. }
    assert (C144 : cell s6a_segs M1 (S + 160) 8 (S + 1384 + 4 * 0)).
    { rewrite Z.mul_0_r, Z.add_0_r. subst M1. repeat (apply cell_write_other; [| tb_len ..]).
      apply cell_write_same; lia. }
    assert (C104 : cell s6a_segs M1 (S + 120) 8 (S + 1384)).
    { subst M1. repeat (apply cell_write_other; [| tb_len ..]). apply cell_write_same; lia. }
    assert (C120 : cell s6a_segs M1 (S + 136) 4 7) by (subst M1; apply cell_write_same; lia).
    pose proof (lens7_all (w_s w) H19h HL7) as L7.
    destruct (ITC bx I0 M1 R1 CODES 0 19 0 7 (S + 136) (zw tab_T) HM1 (HP_mf M M1 HPM MF1)
                ltac:(unfold IBFIX; rewrite !FR1 by reflexivity; exact HF) Hmode R1_10
                ltac:(rewrite R1_11; f_equal; lia) R1_12 R1_13 R1_14 R1_15 R1_1 ret_tabT ltac:(left; reflexivity)
                C144 C120 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros s0 Hs0; fold w; pose proof (L7 (0 + s0) ltac:(lia)); lia)
                ltac:(intros _; split; [lia|]; split; [reflexivity|]; intros s0 Hs0; fold w;
                      pose proof (L7 (0 + s0) ltac:(lia)); lia)
                ltac:(intros E; discriminate E) ltac:(lia) ltac:(lia) ltac:(cbn; lia))
      as (R2 & M2 & MS2 & R2_10 & Hrt & FR2 & HM2 & HP2 & C144' & C120' & Hok & MF2 & KP2).
    assert (CK2 : forall a k x, (FA <= a /\ a + Z.of_nat k <= bc_sp v \/ S <= a /\ a + Z.of_nat k <= S + 7176) ->
                    (a + Z.of_nat k <= S + 808 \/ S + 7176 <= a) -> (a + Z.of_nat k <= S + 160 \/ S + 168 <= a) ->
                    (a + Z.of_nat k <= S + 136 \/ S + 140 <= a) ->
                    cell s6a_segs M1 a k x -> cell s6a_segs M2 a k x).
    { intros a k x Ha D1 D2 D3 Cx. apply (cell_eq_on M1 M2); [sp_lia | sp_lia | | exact Cx].
      intros y Hy. apply KP2; [sp_lia | cbn [in_franges]; first [ solve [ sp_dhide; unfold id in Ha, D1, D2, D3; sp_dstg ltac:(lia) ] | sp_lia ] ]. }
    exists R2, M2. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
    unfold tcall_post. cbv zeta.
    split; [exact (ib_mframeS_trans_l v SCR _ _ _ MF1 MF2)|].
    split; [exact R2_10|]. split; [exact Hrt|].
    split; [intros q Q1 Q2; rewrite (FR2 q Q1); exact (FR1 q Q2)|].
    split; [rewrite FR2 by reflexivity; exact R1_18|].
    split; [exact HM2|]. split; [exact HP2|]. split; [exact C144'|]. split; [exact C120'|]. split; [exact Hok|].
    split; [apply CK2; [tb_zl .. | exact C104]|].
    split; [destruct TF2 as (U8 & U272 & U264); split; [|split]; apply CK2; try tb_zl; assumption|].
    split; [split; [|split; [|split]]; apply CK2; try tb_zl; apply CK1; try tb_zl; assumption|].
    split; [apply CK2; [tb_zl .. | apply CK1; [tb_zl .. | exact KL]]|].
    split; [apply CK2; [tb_zl .. | apply CK1; [tb_zl .. | exact KP]]|].
    intros a x Ha1 Ha2 Cx. apply CK2; [tb_zl .. | apply CK1; [tb_zl .. | exact Cx]].
  Qed.

  (** built: have = 0 stored, on to CODELENS' loop head *)
  Lemma tab_codes_ok : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                              (R2 : bvmap 5 word) (M2 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab11a.ttr v bx I0 R M -> HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
    257 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= 286 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= 30 ->
    tcall_post bx I0 R M R2 M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = 0 ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_T) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M1 /\ clr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (tab_okw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) I0 R1 M1.
  Proof using C FP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M R2 M2 (HM & HF & HV & HK & HT & H19h & HL7 & G24) HPM Hmode Hnl Hnd TP Hrt0.
    unfold tcall_post in TP. cbv zeta in TP.
    destruct TP as (MF2 & R2_10 & Hrt & G2 & R2_18 & HM2 & HP2 & C144' & C120' & Hok & C104 & TF2 & TF & CL2
                    & CP2 & CT).
    pose proof HK as (K22 & K27 & K19 & KL & KT & Klf & KP & Kb & Kh & Kin).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof HT as (T128 & T132 & T136 & T140).
    pose proof (bm_fr _ _ _ _ HM2) as Hfr2.
    pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & _).
    assert (K9 : getr R2 9 = zw FA) by (rewrite G2 by reflexivity; exact F9).
    destruct TF as (T88 & T56 & T176 & T112). destruct TF2 as (U8 & U272 & U264).
    pose proof (bx_NF v C) as (CN1 & CN2 & CN3). unfold IB_NFR in *.
    assert (N47 : bc_NF v + 64 <= 2 ^ 47) by (clear - Am_N; unfold amem_rng, SHB, HIGHMEM_LO in Am_N; lia).
    set (w := b_w bx) in *.
    unfold tab_okw.
    destruct (tab_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work fst snd] in *.
    subst rt. clear Hrt.
    destruct (Hok eq_refl) as (Hlb & Hnx).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    (* BOTH (b3): the return path reads s11 (tkeep's x27), s2 = nlen's cell, and the frame temporaries of the
       counts (88 / 56) and of the call's setup (272 / 264); it sets a7 / t3 / t4 / t5 / t6 *)
    destruct (tab_t_ok RNG M2 R2 FA S (bc_sp v - FA) (bc_NF v) (is_nlen (w_s w)) (is_ndist (w_s w)) K9 R2_10
                ltac:(rewrite G2 by reflexivity; exact K27) R2_18
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) Hnl Hnd DS Am_S Am_F ltac:(lia) ZS2
                ltac:(tb_fs) ltac:(tb_fs) T88 U272 U264 T56 ltac:(tb_fs) ltac:(apply CT; [lia | lia | exact T132])
                ltac:(apply CT; [lia | lia | exact T136])
                ltac:(intros y Hy; apply (bm_map_S _ _ _ _ HM2); lia) FpF FpS FpSs)
      as (R3 & MS3 & R3_17 & R3_28 & R3_29 & R3_30 & R3_31 & FR3).
    set (M3 := wbytes M2 (zw (S + 156)) (Z_to_le_bytes 4 0)).
    assert (C3 : forall a k x, (a + Z.of_nat k <= S + 156 \/ S + 160 <= a) -> 0 <= a -> a + Z.of_nat k <= 2 ^ 64 ->
                   cell s6a_segs M2 a k x -> cell s6a_segs M3 a k x)
      by (intros a k x D Ha1 Ha2 Cx; subst M3; apply cell_write_other; [exact Cx | ..]; tb_len).
    assert (G3 : forall q : reg, reg_in q it_clob_ib = false ->
                 reg_in q [1; 10; 11; 12; 13; 14; 15; 17; 18; 28; 29; 30; 31]%bv = false -> getr R3 q = getr R q).
    { intros q Q1 Q2. rewrite (FR3 q); [| eapply reg_in_sub; [| exact Q2]; reflexivity].
      apply G2; [exact Q1 | eapply reg_in_sub; [| exact Q2]; reflexivity]. }
    exists R3, M3. split; [exact MS3|].
    assert (MF23 : ib_mframe v M2 M3) by (subst M3; tb_mfw 3).
    assert (MF3 : ib_mframeS v SCR M M3) by exact (ib_mframeS_trans_r v SCR _ _ _ MF2 MF23).
    split; [exact MF3|].
    unfold clr. rewrite b_w_bset.
    pose proof (ibmem_sfree_a v C _ I0 M2 (S + 156) (Z_to_le_bytes 4 0) HM2 ltac:(lia) ltac:(tb_len)) as HM3.
    fold M3 in HM3.
    split.
    { pose proof (ibmem_ws v C _ (wset_s (tab_itw w (0, tbl, nx, lb, wk)) (iset_have (w_s (tab_itw w (0, tbl, nx, lb, wk))) 0))
                    I0 M3 HM3) as HM4.
      rewrite bset_w_twice in HM4. apply HM4; try reflexivity.
      apply (sf_same_nolen _ _ _ (ibmem_sf v _ _ _ HM3)); try reflexivity.
      rewrite b_w_bset. cbn [w_s wset_s is_mode iset_work iset_codes]. rewrite Hmode. unfold TABLE, LEN. lia. }
    split; [exact (HP_mf M2 M3 HP2 MF23)|].
    split; [unfold IBFIX; rewrite !G3 by reflexivity; exact HF|].
    split; [unfold IBVARS3 in *; rewrite !G3 by reflexivity; exact HV|].
    split.
    { unfold tkeepc. cbv zeta. rewrite !G3 by reflexivity.
      split; [exact K27|]. split; [exact K19|]. split; [apply C3; [tb_zl | tb_zl | tb_zl | exact CL2]|].
      split; [split; [|split; [|split]]; apply C3; try tb_zl; assumption|].
      split; [exact Klf|]. split; [apply C3; [tb_zl | tb_zl | tb_zl | exact CP2]|].
      split; [exact Kb|]. split; [exact Kh | exact Kin]. }
    split.
    { split; [|split]; apply C3; try tb_zl; assumption. }
    split.
    { unfold tcells. cbn [tab_itw w_s wset_s wset_r iset_have iset_work iset_lenbits iset_next iset_lencode iset_codes
                          is_ncode is_nlen is_ndist is_have].
      split; [apply C3; [tb_zl | tb_zl | tb_zl | apply CT; [lia | lia | exact T128]]|].
      split; [apply C3; [tb_zl | tb_zl | tb_zl | apply CT; [lia | lia | exact T132]]|].
      split; [apply C3; [tb_zl | tb_zl | tb_zl | apply CT; [lia | lia | exact T136]]|].
      subst M3. apply cell_write_same; lia. }
    split; [exact R3_17|]. split; [exact R3_28|]. split; [exact R3_29|]. split; [exact R3_30|].
    split; [exact R3_31|].
    split; [apply C3; [tb_zl | tb_zl | tb_zl | exact C104]|].
    cbn [tab_itw w_s wset_s wset_r iset_have iset_work iset_lenbits iset_next iset_lencode iset_codes
         is_lencode is_lenbits is_next is_have is_mode is_nlen is_ndist].
    split; [reflexivity|].
    split; [apply C3; [tb_zl | tb_zl | tb_zl | exact C120']|].
    split; [apply C3; [tb_zl | tb_zl | tb_zl | exact C144']|].
    split; [exact Hlb|]. split; [lia|]. split; [reflexivity|]. split; [exact Hmode|].
    split; [exact Hnl | exact Hnd].
  Qed.

  (** not built: the msg, mode = BAD, the dispatch *)
  Lemma tab_codes_bad : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte)
                               (R2 : bvmap 5 word) (M2 : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab11a.ttr v bx I0 R M -> HP M -> tcall_post bx I0 R M R2 M2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <> 0 ->
    exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_T) M2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (tab_badw2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) I0 M1 /\ HP M1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (tab_badw2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (tab_badw2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) R1
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (tab_badw2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)))).
  Proof using C FP HP_mf.
    fp_ctx v C RNG FP.
    intros bx I0 R M R2 M2 (HM & HF & HV & HK & HT & H19h & HL7 & G24) HPM TP Hrt0.
    unfold tcall_post in TP. cbv zeta in TP.
    destruct TP as (MF2 & R2_10 & Hrt & G2 & R2_18 & HM2 & HP2 & C144' & C120' & Hok & C104 & TF2 & TF & CL2
                    & CP2 & CT).
    pose proof HK as (K22 & K27 & K19 & KL & KT & Klf & KP & Kb & Kh & Kin).
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_S v C) as (CS1 & CS2 & CS3).
    pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in *.
    pose proof (bx_d_ZS v C) as DZS.
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_d_SW v C) as DSW. pose proof (bx_d_ZW v C) as DZW.
    assert (S47 : S + 7176 <= 2 ^ 47) by (clear - Am_S; unfold amem_rng, SHB, HIGHMEM_LO in Am_S; lia).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    assert (DS : S + 7176 <= FA \/ FA + 504 <= S).
    { assert (P : forall x, S <= x < S + 7176 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sS v C x Hx))) as H. lia. }
      pose proof (ptw_iv S 7176 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). lia. }
    assert (DZF : ZP + 112 <= FA \/ FA + (bc_sp v - FA) <= ZP).
    { assert (P : forall x, ZP <= x < ZP + 112 -> ~ (FA <= x < FA + (bc_sp v - FA))).
      { intros x Hx. pose proof (proj1 (proj2 (bx_d_sZ v C x Hx))) as H. lia. }
      exact (ptw_iv ZP 112 FA (bc_sp v - FA) ltac:(lia) ltac:(lia) P). }
    pose proof HF as (F2 & F8 & F9 & F23 & F3 & F4).
    pose proof (bm_fr _ _ _ _ HM2) as Hfr2.
    pose proof (bm_sh _ _ _ _ HM2) as (_ & _ & ZS2 & ZZ2 & _).
    assert (K9 : getr R2 9 = zw FA) by (rewrite G2 by reflexivity; exact F9).
    pose proof (bx_NF v C) as (CN1 & CN2 & CN3). unfold IB_NFR in *.
    assert (N47 : bc_NF v + 64 <= 2 ^ 47) by (clear - Am_N; unfold amem_rng, SHB, HIGHMEM_LO in Am_N; lia).
    set (w := b_w bx) in *.
    unfold tab_badw2.
    destruct (tab_itr w) as [[[[rt tbl] nx] lb] wk] eqn:Er.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_tbl OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_table OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_bits OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_work fst snd] in *.
    assert (Hrt1 : rt = 1 \/ rt = -1) by lia. clear Hrt Hrt0 Hok.
    assert (E10 : getr R2 10 = zw (rt mod 2 ^ 64))
      by (rewrite R2_10; destruct Hrt1 as [-> | ->]; apply bv_eq; vm_compute; reflexivity).
    assert (Rr : rt mod 2 ^ 64 <> 0 /\ 0 <= rt mod 2 ^ 64 < 2 ^ 64)
      by (split; [|split]; destruct Hrt1 as [-> | ->]; vm_compute; first [reflexivity | intros Hq; discriminate Hq]).
    assert (ShZ : cell s6a_segs M2 (shadow_of (ZP + 48)) 1 0)
      by (apply (shz0_cell s6a_segs M2 ZP 112); [lia | lia | lia | exact ZZ2 | lia]).
    assert (Sh8 : cell s6a_segs M2 (shadow_of (S + 8)) 1 0)
      by (apply (shz0_cell s6a_segs M2 S 7176); [lia | lia | lia | exact ZS2 | lia]).
    (* BOTH (b3): the both BAD path reads neither left nor put; it sets a7 and t3 again *)
    destruct (tab_t_bad RNG M2 R2 FA S ZP (bc_sp v - FA) (bc_NF v) (rt mod 2 ^ 64)
                K9 E10 (proj1 Rr) (proj2 Rr)
                ltac:(lia) ltac:(lia) CS3 ltac:(lia) CZ3 ltac:(lia) DS DZS DZF Am_S Am_Z Am_F ltac:(lia)
                ltac:(tb_fs) ltac:(tb_fs) ShZ ltac:(tb_fs) ltac:(tb_fs) ltac:(tb_fs) Sh8 ltac:(tb_fs) ltac:(tb_fs)
                ltac:(intros y Hy; apply (bm_map_Z _ _ _ _ HM2); lia)
                ltac:(intros y Hy; apply (bm_map_S _ _ _ _ HM2); lia) FpF FpS FpSs FpZ FpZs)
      as (R3 & MS3 & R3_17 & R3_28 & FR3).
    set (M3 := wbytes (wbytes M2 (zw (ZP + 48)) (Z_to_le_bytes 8 tab_msg_codes)) (zw (S + 8)) (Z_to_le_bytes 4 BAD)).
    assert (G3 : forall q : reg, reg_in q it_clob_ib = false ->
                 reg_in q [1; 10; 11; 12; 13; 14; 15; 17; 18; 28]%bv = false -> getr R3 q = getr R q).
    { intros q Q1 Q2. rewrite (FR3 q); [| eapply reg_in_sub; [| exact Q2]; reflexivity].
      apply G2; [exact Q1 | eapply reg_in_sub; [| exact Q2]; reflexivity]. }
    exists R3, M3. split; [exact MS3|].
    assert (MF23 : ib_mframe v M2 M3) by (subst M3; tb_mfo 3; tb_mfw 4).
    assert (MF3 : ib_mframeS v SCR M M3) by exact (ib_mframeS_trans_r v SCR _ _ _ MF2 MF23).
    split; [exact MF3|].
    split.
    { pose proof (ibmem_sf v _ _ _ HM2) as SF2. rewrite b_w_bset in SF2.
      destruct SF2 as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
      apply (ibmem_sstore v _ _ I0 M2 M3 C HM2); [intros x Hx; subst M3; apply wbytes_grows, wbytes_grows, Hx
                                                 | | | | reflexivity | reflexivity | reflexivity | reflexivity].
      - intros x X1 X2. subst M3. rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; first [reflexivity | tb_zl].
      - unfold ib_sfields. cbn [tab_itw w_s wset_s wset_c wset_r is_mode is_last is_wsize is_whave is_window
                                is_lencode is_distcode is_lenbits is_distbits is_codes iset_mode iset_work iset_lenbits
                                iset_next iset_lencode iset_codes] in *.
        subst M3.
        split; [apply cell_write_same; lia|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Slast | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Sws | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Swh | ..] | ..]; tb_len|].
        split; [apply cell_write_other; [apply cell_write_other; [exact Swp | ..] | ..]; tb_len|].
        split; [apply cells_write_other; [apply cells_write_other; [exact Swin | ..] | ..]; tb_len|].
        split; [intros Hm; exfalso; vm_compute in Hm; discriminate Hm|].
        apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len |].
        apply (ibarrs_wbytes v); [lia | lia | lia | tb_len | tb_len | tb_len | exact Sarrs].
      - exists tab_msg_codes. subst M3. apply cell_write_other; [apply cell_write_same; lia | ..]; tb_len. }
    split; [exact (HP_mf M2 M3 HP2 MF23)|].
    split.
    { unfold IBHEAD. split; [unfold IBFIX; rewrite !G3 by reflexivity; exact HF|].
      split; [exact R3_17 | exact R3_28]. }
    split.
    { unfold IBVARS3 in HV. unfold IBVARS. cbv zeta. rewrite !G3 by reflexivity.
      destruct HV as (V25 & V21 & V24). split; [exact V25|]. split; [exact V21 | exact V24]. }
    (* BOTH (b3): no store of left on this path: its cell is carried across the msg and the mode *)
    match goal with |- cell _ _ _ _ ?x => replace x with (ir_left (w_r w)) by reflexivity end.
    subst M3. apply cell_write_other; [apply cell_write_other; [exact CL2 | ..] | ..]; tb_len.
  Qed.

  Lemma tab_codes : forall (bx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab11a.ttr v bx I0 R M -> HP M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.TABLE ->
    257 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_nlen (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= 286 -> 1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ndist (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <= 30 ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) = 0 ->
       exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab6a.tab_L) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M1 /\ clr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (tab_okw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) I0 R1 M1)
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.Callee6i.it_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_TabMa.tab_itr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) <> 0 ->
       exists R1 M1, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_Tab5a.tab_C) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.pcb_disp) M1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_FrSa.ib_mframeS v SCR M M1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.bset_w bx (tab_badw2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))) I0 M1 /\ HP M1
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBHEAD v (tab_badw2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) R1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBVARS v (tab_badw2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx)) R1
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M1 (FA + 376) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r (tab_badw2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InfBack.b_w bx))))).
  Proof using C FP HP_mf ITC.
    fp_ctx v C RNG FP.
    intros bx I0 R M HT HPM Hmode Hnl Hnd.
    destruct (tab_codes_call bx I0 R M HT HPM Hmode) as (R2 & M2 & MS2 & TP).
    split.
    - intros Hok. destruct (tab_codes_ok bx I0 R M R2 M2 HT HPM Hmode Hnl Hnd TP Hok) as (R1 & M1 & MS & MF & CL).
      exists R1, M1. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS)|]. split; [exact MF | exact CL].
    - intros Hbad. destruct (tab_codes_bad bx I0 R M R2 M2 HT HPM TP Hbad) as (R1 & M1 & MS & P).
      exists R1, M1. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS) | exact P].
  Qed.
End Codes.
End FXG.
