(*                    (ASan deflate kit, footprint form): _tr_stored_block at the kit's DI level, from a walk whose sp
   is spc (inside the free window, with room for _tr_stored_block's 32-byte frame and __asan_memcpy's 4 KiB window),
   for any buf / len / last: D6U/DeflStoredCall6u.call_tsb_g over TrStoredApi6a.tr_stored_block_run6aF
   (TrStored6aB.tr_stored_block_run6aF_ok), its rng premises from DeflKitF6a.DKF. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrStoredApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrStored6aB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).    
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* tr_stored_block keeps the window, prev, head, strm and the sizes, for any buf / len / last (U's tsbg_* ) *)
Lemma tsbg_windowA : forall s buf len last, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block s buf len last) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window s.
Proof using. intros. exact (k_tr_stored_block ds_window true true keeps_window eq_refl s buf len last). Qed.
Lemma tsbg_prevA : forall s buf len last, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block s buf len last) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_prev s.
Proof using. intros. exact (k_tr_stored_block ds_prev true true DeflSlow6_1_free.keeps_prev eq_refl s buf len last). Qed.
Lemma tsbg_headA : forall s buf len last, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block s buf len last) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_head s.
Proof using. intros. exact (k_tr_stored_block ds_head true true DeflSlow6_1_free.keeps_head eq_refl s buf len last). Qed.
Lemma tsbg_strmA : forall s buf len last, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block s buf len last) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s.
Proof using. intros. exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s buf len last). Qed.
Lemma tsbg_sizesA : forall s buf len last, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.ds_sizes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block s buf len last) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.ds_sizes s.
Proof using. intros. exact (k_tr_stored_block DeflSlow6_1_free.ds_sizes true true DeflSlow6_1_free.keeps_sizes eq_refl s buf len last). Qed.

Section KitT.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word)
          (sp K FR : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk.
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in H.

(* what _tr_stored_block may write: the state, the pending buffer, its frame and __asan_memcpy's window below spc *)
Definition Ftsb (spc : Z) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := [(S, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE); (PB, PBL); (spc - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrStoredApi6a.SB_FRAME6a - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrStoredApi6a.SB_FRAME6a + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK)].

Lemma call_tsb_gA : forall regs m1 m X (ra' : word) (spc : Z) (buf : option Z) (bufp len last : Z),
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block X buf len last) <= PBL ->
  0 <= last <= 1 -> 0 <= len < 2 ^ 32 ->
  match buf with
  | None => bufp = 0 /\ len = 0
  | Some off => bufp = W + off /\ 0 <= off /\ off + len <= 2 * ws
                /\ (forall j, off <= j < off + len -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) j < 256)
  end ->
  sp - K + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrStoredApi6a.SB_FRAME6a + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK <= spc <= sp - FR ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bufp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw last ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw spc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' ->
  exists R m',
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_stored_block) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_stored_block X buf len last) /\ AF m'
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrStoredApi6a.SB_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out (Ftsb spc) m m'.
Proof using fx ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY.   (* pin (           ): the port's closed arity (About, c21) *)
  intros regs m1 m X ra' spc buf bufp len last HDI HAF Hret HBI Hroom Hlast Hlen Hbuf Hspc P10 P11 P12 P13 P2 P1.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). unfold mapped in MF.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (BA1 & BA2 & BA3 & _). pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & FS & FW & _ & _ & FP & _ & _ & FSw & FWw & _ & _ & FPw & _).
  unfold SB_FRAME6a, AM_STK in Hspc |- *. unfold HIGHMEM_LO in HHI.
  apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05. apartF 1%nat 5%nat A15.
  apartF 0%nat 2%nat A02. apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25.
  clear A0 A2 A3 A4 A6 A7.
  assert (HBRH : BRH (Ftsb spc) S p PBL).
  { unfold BRH, Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. split; [lia|]. split; [lia|]. split; [lia|].
    split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. split; [intros x Hx; cbn; lia|]. intros x Hx; cbn; lia. }
  assert (Hcf : call_frame (Ftsb spc) m S PB PBL spc (SB_FRAME6a + AM_STK)).
  { unfold call_frame, Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. split; [lia|]. split; [intros x Hx; cbn; lia|].
    split; [intros x Hx; apply MF; lia|]. split; lia. }
  assert (HNI : forall x, in_franges (Ftsb spc) x -> ~ (IMG6A_LO <= x < IMG6A_HI)).
  { intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold Ftsb, ZRF, ds6_SIZE, SB_FRAME6a, AM_STK in *.
    cbn [in_franges] in Hx |- *. destruct Hx as [Hx|[Hx|[Hx|[]]]]; [right; left | do 5 right; left | left]; lia. }
  assert (Hsrc : tsb_src6a (Ftsb spc) m p X buf bufp len).
  { intros Hnz. destruct buf as [off|]; [| exfalso; destruct Hbuf as [_ E]; exact (Hnz E)].
    destruct Hbuf as (Hbp & Ho & Hol' & Hwb).
    exists off. split; [reflexivity|]. split; [exact Hbp|]. split; [exact Ho|]. split; [rewrite Lw; exact Hol'|].
    split; [exact Cw|]. split; [exact Hwb|]. split; [lia|]. split; [rewrite Lw; lia|].
    rewrite Lw. split.
    { unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia. }
    split; [exact H2 | exact WW]. }
  assert (HSKc : stk_shz0 s6a_segs m (spc - SB_FRAME6a) AM_STK).
  { unfold stk_shz0, SB_FRAME6a, AM_STK in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  destruct (TrStored6aB.tr_stored_block_run6aF_ok RNG (Ftsb spc) m m S p PBL X ra' regs spc buf bufp len last AMEMCPY
              HBRH ltac:(unfold Ftsb; apply sub_franges_here; pose proof HBRH as (HS1 & _); unfold dsl_SIZE, ds6_SIZE in *; lia)
              Hret
              (BR_self s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc _ (Ftsb spc) _ _ _ _ _ _ HB)
              HBI Hroom Hlast Hlen ltac:(lia) Hcf HNI Hsrc (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) RTC HMI H1 H5 A1 A5 WPB HSKc
              ltac:(unfold SB_FRAME6a, AM_STK, HIGHMEM_LO; lia) ltac:(lia) P10 P11 P12 P13 P2 P1
              FI ltac:(eapply rng_sub; [exact FK | unfold SB_FRAME6a, AM_STK; lia | unfold SB_FRAME6a, AM_STK; lia])
              FS ltac:(apply wsr_shzK; [lia | unfold dsl_SIZE; lia | exact FSw]) FP FPw
              ltac:(intros Hnz; destruct buf as [off|]; [| exfalso; destruct Hbuf as [_ E]; exact (Hnz E)];
                    destruct Hbuf as (Hbp & Ho & Hol' & _); rewrite Hbp;
                    split; [eapply rng_sub; [exact FW | lia | lia] | eapply wsr_subK; [exact FWw | lia | lia | lia]]))
    as (R & m' & Hms & HB' & HSK' & Hfr). unfold A6A_TR_STORED_BLOCK in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
              (DeflKit6a.Fd S p zp ds sp K) (Ftsb spc) mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  {  
    unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx;
      unfold DeflKit6a.Fd, ZRF; cbn [in_franges]; unfold ds6_SIZE, dsl_SIZE in *;
      [ first [ (right; left; lia) | lia ]
      | first [ (do 5 right; left; lia) | lia ]
      | first [ (left; lia) | lia ] ]. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  assert (FG : forall x, in_franges (Ftsb spc) x -> in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X)) x).
  {  
    unfold Ftsb, SB_FRAME6a, AM_STK. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; unfold DeflKit6a.GDo; cbn [in_franges];
      unfold ds6_SIZE, dsl_SIZE in *;
      [ first [ (right; left; lia) | lia ]
      | first [ (do 5 right; left; lia) | lia ]
      | first [ (left; lia) | lia ] ]. }
  assert (HFM : forall x : word, in_franges (Ftsb spc) (bv_unsigned x) -> m x <> None).
  { unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx;
      [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia]. }
  exists R, m'. split; [exact Hms|]. split; [| split; [| split; [exact Hfr | exact Hag]]].
  - pose proof (tsbg_sizesA X buf len last) as Esz. unfold DeflSlow6_1_free.ds_sizes in Esz.
    assert (Esz1 : ds_w_size (tr_stored_block X buf len last) = ds_w_size X) by congruence.
    assert (Esz2 : ds_hash_size (tr_stored_block X buf len last) = ds_hash_size X) by congruence.
    assert (Esz3 : ds_lit_bufsize (tr_stored_block X buf len last) = ds_lit_bufsize X) by congruence.
    split; [exact HB2|]. split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite tsbg_windowA, tsbg_prevA, tsbg_headA, tsbg_strmA.
    eapply (RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ (Ftsb spc) HR Hag); try exact HGR'; try exact HFM.
    + exact FG.
    + unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 3%nat A13. apartF 3%nat 5%nat A35. apartF 0%nat 3%nat A03.
      unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin;
        [ first [ (clear A35 A03; lia) | lia ] | first [ (clear A13 A03; lia) | lia ] | first [ (clear A13 A35; lia) | lia ] ].
    + apartF 1%nat 4%nat A14. apartF 4%nat 5%nat A45. apartF 0%nat 4%nat A04.
      unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin;
        [ first [ (clear A45 A04; lia) | lia ] | first [ (clear A14 A04; lia) | lia ] | first [ (clear A14 A45; lia) | lia ] ].
    + apartF 1%nat 6%nat A16. apartF 5%nat 6%nat A56. apartF 0%nat 6%nat A06.
      unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin;
        [ first [ (clear A56 A06; lia) | lia ] | first [ (clear A16 A06; lia) | lia ] | first [ (clear A16 A56; lia) | lia ] ].
    + apartF 1%nat 8%nat A18. apartF 5%nat 8%nat A58. apartF 0%nat 8%nat A08.
      unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin;
        [ first [ (clear A58 A08; lia) | lia ] | first [ (clear A18 A08; lia) | lia ] | first [ (clear A18 A58; lia) | lia ] ].
    + apartF 1%nat 7%nat A17. apartF 5%nat 7%nat A57. apartF 0%nat 7%nat A07.
      unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin;
        [ first [ (clear A57 A07; lia) | lia ] | first [ (clear A17 A07; lia) | lia ] | first [ (clear A17 A57; lia) | lia ] ].
  - eapply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA (Ftsb spc) (ds_strm X) m m' HAF Hag FG). lia.
Qed.

End KitT.
End FXG.
