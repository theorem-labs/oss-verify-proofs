(*            (shared C5               , rules                ):                                 ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    (ASan deflate kit, footprint form): deflate_stored's copies INTO the window (the used / slide part
   after the copy loop) at the kit's DI level, for any frame: [DI_st_win_f] (a window write that agrees with a byte
   function on [off, off + n) and with the old window elsewhere), [AF_win] (the write keeps AF6a: the window is no shadow
   and no image), [DI_st_matches] / [DI_st_high_water] (the two scalar stores DeflKit6a has no DI_st_ for), all ported
   from D6U/DeflStoredCall6u; [call_amcww6aF], __asan_memcpy(window + off, window + a, n), and [call_amciw6aF],
   __asan_memcpy(window + off, input + a, n), in the footprint form (DeflAwF6a.call_amcw6aF with the window as the
   destination). *)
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
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section KitWin.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp K FR : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Local Abbreviation BRm := (BR s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Abbreviation in_Fd := (DeflKit6a.in_Fd S p zp ds sp K).

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.
Local Ltac mappedF i H :=
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH i ltac:(lia)) as H; unfold ZRF in H; cbn [nth fst snd] in H;
  unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* ------------------------------------------------------------------ *)
(* a write into the window                                              *)
(* ------------------------------------------------------------------ *)

Lemma DI_st_win_f : forall m1 m X off (f : Z -> Z) a (n : nat) (w' : arr),
  DI m1 m X -> 0 <= off -> off + Z.of_nat n <= 2 * ws ->
  (forall j, a <= j < a + Z.of_nat n -> 0 <= f j < 256) ->
  arr_len w' = arr_len (ds_window X) ->
  (forall i, 0 <= i < 2 * ws ->
     arr_get w' i = if (off <=? i) && (i <? off + Z.of_nat n) then f (a + (i - off)) else arr_get (ds_window X) i) ->
  DI m1 (wbytes m (zw (W + off)) (fbytes f a n)) (set_window X w').
Proof.
  intros m1 m X off f a n w' HDI Hoff Hon Hf Hlw Hw'.
  pose proof HDI as (HB & HR & HS3). pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (wf_hsz _ HWF) as Whs. pose proof (wf_lbs _ HWF) as Wlbs.
  set (bs := fbytes f a n).
  assert (Hlb : length bs = n) by (subst bs; apply fbytes_length).
  apartF 1%nat 2%nat A12. apartF 2%nat 5%nat A25. apartF 2%nat 3%nat A23. apartF 2%nat 4%nat A24.
  apartF 2%nat 6%nat A26. apartF 2%nat 7%nat A27. apartF 2%nat 8%nat A28. apartF 0%nat 2%nat A02.
  pose proof HM as (_ & _ & _ & _ & HGR).
  mappedF 2%nat M2.
  split.
  { (* speed (    ;          ): the four range side goals by a lia over the bounds only, the full lia as the fallback *)
    apply (DeflKit6a.BR_st_far _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb;
      [exact HB | first [ (clear - Hoff Hon Hlb Wws HW; lia) | lia ] | first [ (clear - Hoff Hon Hlb Wws HW; lia) | lia ]
       | first [ (clear - Hoff Hon Hlb Wws HW; lia) | lia ] | first [ (clear - Hoff Hon Hlb Wws HW; lia) | lia ] |].
    intros x Hx. apply in_Fd. first [ (clear - Hx Hoff Hon Hlb; lia) | lia ]. }   (* speed (    ;          , the placed ASan twin's form): the bare lia took 97.9 s over the apart disjunctions *)
  split; [| dsred; exact HS3].
  dsred. unfold DeflKit6a.RZ.
  split.
  { rewrite Hlw, Lw.
    pose proof (cells_wbytes_bytes s6a_segs m W (2 * ws) (arr_get (ds_window X)) off bs ltac:(rewrite <- Lw; exact Cw)
                  ltac:(lia) ltac:(rewrite Hlb; lia) ltac:(lia) ltac:(lia)) as Hc.
    refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.cells_ext _ _ _ _ _ _ _ _ _ Hc). intros i Hi. cbn beta. rewrite (Hw' i Hi), Hlb.
    destruct (Z.leb_spec off i), (Z.ltb_spec i (off + Z.of_nat n)); cbn [andb]; try reflexivity; try lia.
    subst bs. rewrite fbytes_nth by (try lia; intros j Hj; apply Hf; lia). f_equal; lia. }
  split; [apply cells_write_other; rewrite ?Hlb; [exact Cp | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply cells_write_other; rewrite ?Hlb; [exact Ch | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [apply zsl_scalars_frame; rewrite ?Hlb; unfold zsl_SIZE; [exact Zs | lia | lia | lia | lia | lia]|].
  split; [unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; rewrite ?Hlb; [exact Zi | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split; [unfold zsl_outA6a in *; apply cells_write_other; rewrite ?Hlb; [exact Zo | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]|].
  split.
  { apply (DeflKit6a.RZmisc_st _ _ _ _ _ _ _ _ _ _ _ HH); rewrite ?Hlb; [exact HM | lia | lia | | lia |].
    - unfold DeflKit6a.GDo. apply sub_franges_later. apply sub_franges_later. apply sub_franges_here; lia.
    - intros x Hx. apply HGR. apply M2. lia. }
  unfold DeflKit6a.CST in *. rewrite Hlw. exact HC.
Qed.

Lemma AF_win : forall m1 m X (off : Z) bs,
  DI m1 m X -> AF m -> 0 <= off -> off + Z.of_nat (length bs) <= 2 * ws -> AF (wbytes m (zw (W + off)) bs).
Proof.
  intros m1 m X off bs HDI HAF Hoff Hon.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & HC) & _). pose proof HC as (_ & _ & _ & _ & Eout & Hao & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & _).
  apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA [(W + off, Z.of_nat (length bs))] (ds_strm X) m); [exact HAF | | | lia].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. unfold DeflKit6a.GDo. cbn [in_franges]. right; right; left. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* matches (S + 5928) and high_water (S + 5952)                        *)
(* ------------------------------------------------------------------ *)

Local Ltac other9 A :=
  apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.

Local Ltac scalar_head6 UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (DeflKit6a.BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9 D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (DeflKit6a.HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_matches6a : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 v)) (set_matches s v).
Proof. scalar_head6 (dsl_upd_matches s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_high_water6a : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 5952)) (Z_to_le_bytes 8 v)) (set_high_water s v).
Proof. scalar_head6 (dsl_upd_high_water s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalar6 BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (DeflKit6a.RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_matches : forall m1 m X v a, DI m1 m X -> a = S + 5928 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_matches X v).
Proof. di_scalar6 BR_st_matches6a. Qed.
Lemma DI_st_high_water : forall m1 m X v a, DI m1 m X -> a = S + 5952 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_high_water X v).
Proof. di_scalar6 BR_st_high_water6a. Qed.

(* ------------------------------------------------------------------ *)
(* __asan_memcpy into the window, in the footprint form                 *)
(* ------------------------------------------------------------------ *)

Hypothesis HF : DKF RNG K S sp p zp ds.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.

(* the slide: memcpy(window, window + w_size, strstart) *)
Lemma call_amcww6aF : forall regs m1 m X (off a : Z) (n : nat) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' ->
  0 <= off -> off + Z.of_nat n <= 2 * ws -> 0 <= a -> a + Z.of_nat n <= 2 * ws ->
  (off + Z.of_nat n <= a \/ a + Z.of_nat n <= off) ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (W + off) -> getr regs 11 = zw (W + a) -> getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)] (wbytes m (zw (W + off)) (fbytes (arr_get (ds_window X)) a n)) m'
    /\ getr R 10 = zw (W + off) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X off a n ra' spc HDI HAF Hret Hoff0 Hoff1 Ha0 Ha1 Hdj Hspc P1 P2 P10 P11 P12.
  set (bs := fbytes (arr_get (ds_window X)) a n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (Cw & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  rewrite Lw in Cw.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  mappedF 2%nat M2.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & FW & _ & _ & _ & _ & _ & _ & FWw & _).
  apartF 0%nat 2%nat Ap02.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A2. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  destruct (AMEMCPY RNG m regs (W + off) (W + a) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m W (2 * ws)); [exact Cw | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia)
              ltac:(intros Hn; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H2 | lia | lia | lia | lia]]
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H2 | lia | lia | lia | lia]]|]; split;
                        [ apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia]
                        | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FW | lia | lia]) ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact FWw | lia | lia | lia]
                                      | eapply wsr_subK; [exact FWw | lia | lia | lia]]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (W + off)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(W + off, Z.of_nat (length bs))] m (wbytes m (zw (W + off)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.

(* the used copies: memcpy(window + off, next_in - k, k) *)
Lemma call_amciw6aF : forall regs m1 m X (off a : Z) (n : nat) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' ->
  0 <= off -> off + Z.of_nat n <= 2 * ws -> 0 <= a -> a + Z.of_nat n <= ILEN ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (W + off) -> getr regs 11 = zw (INP + a) -> getr regs 12 = zw (Z.of_nat n) ->
  (* (B): the copy is never empty (read_buf returns before it at len = 0) *)
  0 < Z.of_nat n ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)] (wbytes m (zw (W + off)) (fbytes (arr_get (cs_input (ds_strm ds))) a n)) m'
    /\ getr R 10 = zw (W + off) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X off a n ra' spc HDI HAF Hret Hoff0 Hoff1 Ha0 Ha1 Hspc P1 P2 P10 P11 P12 Hn0.
  set (bs := fbytes (arr_get (cs_input (ds_strm ds))) a n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (_ & _ & _ & _ & Zi & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  unfold zsl_input in Zi. rewrite Ein in Zi.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  assert (IL0 : 0 < ILEN) by (clear - Ha0 Ha1 Hn0; lia). specialize (WIN IL0).
  pose proof WIN as (AIN & _).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  mappedF 2%nat M2.
  pose proof (dkf_open _ _ _ _ _ _ _ HF)
    as (FI & FK & _ & FW & _ & _ & _ & _ & _ & _ & FWw & _ & _ & _ & _ & _ & FIN & FINw).
  specialize (FIN IL0). specialize (FINw IL0).
  apartF 2%nat 8%nat Ap28. apartF 0%nat 2%nat Ap02. apartF 0%nat 8%nat Ap08.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A2, AIN. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  (* speed (    ;          , the form of the placed ASan DeflAwF6a's calls,          's edit there): the same call, its
     arguments in the same order, in four sentences (pose proof + three specialize), then the destruct (one took 1.84 s) *)
  pose proof (AMEMCPY RNG m regs (W + off) (INP + a) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m INP ILEN); [exact Zi | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M2; lia)) as KMC.
  specialize (KMC ltac:(intros Hn; split;
                      [ apply HI; lia
                      | split; [apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H2 | lia | lia | lia | lia]]|]; split;
                        [ apply (asan_win_rwin m INP ILEN); [exact WIN | lia | lia | lia | lia]
                        | apply (asan_win_rwin m W (2 * ws)); [exact WW | lia | lia | lia | lia] ] ])).
  specialize (KMC RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12).
  specialize (KMC FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FIN | lia | lia]) ltac:(eapply rng_sub; [exact FW | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact FINw | lia | lia | lia]
                                      | eapply wsr_subK; [exact FWw | lia | lia | lia]])).
  destruct KMC as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (W + off)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(W + off, Z.of_nat (length bs))] m (wbytes m (zw (W + off)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.

End KitWin.
End FXG.
