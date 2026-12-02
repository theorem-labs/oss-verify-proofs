(*             (            ;     speed edition, SUPERSEDES         ): the five RZ_agree side goals keep, per case
   of Ftsb, only that case's apartness fact before lia (the whole-context lia the fallback) *)
(*            (shared C5               , rules               ):                                  ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan deflate kit, footprint form): _tr_stored_block at the kit's DI level, from a walk whose sp
   is spc (inside the free window, with room for _tr_stored_block's 32-byte frame and __asan_memcpy's 4 KiB window),
   for any buf / len / last: D6U/DeflStoredCall6u.call_tsb_g over TrStoredApi6a.tr_stored_block_run6aF
   (TrStored6aB.tr_stored_block_run6aF_ok), its rng premises from DeflKitF6a.DKF. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrStoredApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrStored6aB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*              #[local], GLOBAL REDEFINITIONS class A *)
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* tr_stored_block keeps the window, prev, head, strm and the sizes, for any buf / len / last (U's tsbg_* ) *)
Lemma tsbg_windowA : forall s buf len last, ds_window (tr_stored_block s buf len last) = ds_window s.
Proof. intros. exact (k_tr_stored_block ds_window true true keeps_window eq_refl s buf len last). Qed.
Lemma tsbg_prevA : forall s buf len last, ds_prev (tr_stored_block s buf len last) = ds_prev s.
Proof. intros. exact (k_tr_stored_block ds_prev true true DeflSlow6_1_free.keeps_prev eq_refl s buf len last). Qed.
Lemma tsbg_headA : forall s buf len last, ds_head (tr_stored_block s buf len last) = ds_head s.
Proof. intros. exact (k_tr_stored_block ds_head true true DeflSlow6_1_free.keeps_head eq_refl s buf len last). Qed.
Lemma tsbg_strmA : forall s buf len last, ds_strm (tr_stored_block s buf len last) = ds_strm s.
Proof. intros. exact (k_tr_stored_block ds_strm true true keeps_strm eq_refl s buf len last). Qed.
Lemma tsbg_sizesA : forall s buf len last, DeflSlow6_1_free.ds_sizes (tr_stored_block s buf len last) = DeflSlow6_1_free.ds_sizes s.
Proof. intros. exact (k_tr_stored_block DeflSlow6_1_free.ds_sizes true true DeflSlow6_1_free.keeps_sizes eq_refl s buf len last). Qed.

Section KitT.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp K FR : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* what _tr_stored_block may write: the state, the pending buffer, its frame and __asan_memcpy's window below spc *)
Definition Ftsb (spc : Z) : franges := [(S, ds6_SIZE); (PB, PBL); (spc - SB_FRAME6a - AM_STK, SB_FRAME6a + AM_STK)].

Lemma call_tsb_gA : forall regs m1 m X (ra' : word) (spc : Z) (buf : option Z) (bufp len last : Z),
  DI m1 m X -> AF m -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL ->
  0 <= last <= 1 -> 0 <= len < 2 ^ 32 ->
  match buf with
  | None => bufp = 0 /\ len = 0
  | Some off => bufp = W + off /\ 0 <= off /\ off + len <= 2 * ws
                /\ (forall j, off <= j < off + len -> 0 <= arr_get (ds_window X) j < 256)
  end ->
  sp - K + SB_FRAME6a + AM_STK <= spc <= sp - FR ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len -> getr regs 13 = zw last ->
  getr regs 2 = zw spc -> getr regs 1 = ra' ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_stored_block) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (tr_stored_block X buf len last) /\ AF m'
    /\ (forall r : reg, reg_in r SB_CLOB6a = false -> getr R r = getr regs r)
    /\ agree_out (Ftsb spc) m m'.
Proof.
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
              (BR_self s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc _ (Ftsb spc) _ _ _ _ _ _ HB)
              HBI Hroom Hlast Hlen ltac:(lia) Hcf HNI Hsrc (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) RTC HMI H1 H5 A1 A5 WPB HSKc
              ltac:(unfold SB_FRAME6a, AM_STK, HIGHMEM_LO; lia) ltac:(lia) P10 P11 P12 P13 P2 P1
              FI ltac:(eapply rng_sub; [exact FK | unfold SB_FRAME6a, AM_STK; lia | unfold SB_FRAME6a, AM_STK; lia])
              FS ltac:(apply wsr_shzK; [lia | unfold dsl_SIZE; lia | exact FSw]) FP FPw
              ltac:(intros Hnz; destruct buf as [off|]; [| exfalso; destruct Hbuf as [_ E]; exact (Hnz E)];
                    destruct Hbuf as (Hbp & Ho & Hol' & _); rewrite Hbp;
                    split; [eapply rng_sub; [exact FW | lia | lia] | eapply wsr_subK; [exact FWw | lia | lia | lia]]))
    as (R & m' & Hms & HB' & HSK' & Hfr). unfold A6A_TR_STORED_BLOCK in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
              (DeflKit6a.Fd S p zp ds sp K) (Ftsb spc) mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { (*             (   ): per case of Ftsb, its own region of Fd (S 2nd, PB 6th, frame 1st); whole-goal lia the fallback *)
    unfold Ftsb, ds6_SIZE, dsl_SIZE, SB_FRAME6a, AM_STK. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx;
      unfold DeflKit6a.Fd, ZRF; cbn [in_franges]; unfold ds6_SIZE, dsl_SIZE in *;
      [ first [ (right; left; lia) | lia ]
      | first [ (do 5 right; left; lia) | lia ]
      | first [ (left; lia) | lia ] ]. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  assert (FG : forall x, in_franges (Ftsb spc) x -> in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X)) x).
  { (*             (   ): per case of Ftsb, its own region of GDo (S 2nd, PB 6th, frame 1st); whole-goal lia the fallback *)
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
