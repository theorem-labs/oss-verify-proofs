(* RETARGET     (                             ): 4 place(s) where the 11-15 image range [       ,         ) or its shadow stood in DECIMAL (rng RNG 65536         / rng RNG                  , or the IMG6A_* Definitions) -> the AU image by name: rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) and rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo), as       ArmStmtA / SpineStmtA. *)
(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* reloc14 7ff12c66ac714cde93424219426dc00f *)
(*                    (ASan deflate kit, footprint form;                 ): the kit's footprint fact DKF and the kit's
   callee wrappers in the footprint form. DKF RNG holds the image, each of the kit's regions (D6S/DeflBlkApi6.ZRF: the
   stack window [sp - K, sp), the state, window, prev, head, the pending buffer, the z_stream and the output buffer)
   and the input, and the shadow of the 64-byte windows of each heap region and of the input (CalleeF6a.win_shad_rng,
   the form __asan_memcpy / __asan_memset take; a walk's own shadow reads follow by wsr_divK), and (r2,          
         ) the image's shadow (dkf_imgsh; it holds the checksum tables' shadow). call_bits6aF and
   call_amc6aF are DeflKitA6a.call_bits6a / call_amc6a over TrSmallApiF6a.tr_flush_bits_run6aF and
   CalleeFk6a.asan_memcpy_run6aFk. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface ZChkAdl DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 DeflSlow6_1_free DeflSlow6_4_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Arr Step Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** * Shadow footprints *)

(* the shadow of the 64-byte windows of [P, P + n) holds the shadow of [P, P + n), in symex's address form *)
Lemma wsr_divK : forall RNG P n, 0 <= P -> 0 < n -> win_shad_rng RNG P n ->
  rng RNG (P / 2 ^ 3 + 2147450880) ((P + n - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).
Proof.
  intros RNG P n HP Hn H. unfold win_shad_rng, AsanEmbed.shad, AsanEmbed.ASHOFF in H.
  rewrite !Z.shiftr_div_pow2 in H by lia.
  eapply rng_sub; [exact H | |]; Z.div_mod_to_equations; lia.
Qed.

(* ... and in shz0's form *)
Lemma wsr_shzK : forall RNG P n, 0 <= P -> 0 < n -> win_shad_rng RNG P n ->
  rng RNG (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros RNG P n HP Hn H. pose proof (wsr_divK RNG P n HP Hn H) as D.
  unfold shadow_of, nshz, SHB. rewrite !Z.shiftr_div_pow2 by lia.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). exact D.
Qed.

(* the windows of a slice lie inside the windows of the region *)
Lemma wsr_subK : forall RNG P n P' n', win_shad_rng RNG P n -> 0 <= P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H H1 H2 H3. unfold win_shad_rng in *.
  assert (Hm : forall x y, 0 <= x <= y -> AsanEmbed.shad x <= AsanEmbed.shad y).
  { intros x y Hxy. unfold AsanEmbed.shad. rewrite !Z.shiftr_div_pow2 by lia.
    apply Z.add_le_mono_l, Z.div_le_mono; lia. }
  assert (A1 : 0 <= 64 * (P / 64) <= 64 * (P' / 64)).
  { split; [apply Z.mul_nonneg_nonneg; [lia | apply Z.div_pos; lia] | apply Z.mul_le_mono_nonneg_l; [lia | apply Z.div_le_mono; lia]]. }
  assert (A2 : 0 <= 64 * ((P' + n' + 63) / 64) <= 64 * ((P + n + 63) / 64)).
  { split; [apply Z.mul_nonneg_nonneg; [lia | apply Z.div_pos; lia] | apply Z.mul_le_mono_nonneg_l; [lia | apply Z.div_le_mono; lia]]. }
  pose proof (Hm _ _ A1) as M1. pose proof (Hm _ _ A2) as M2.
  eapply rng_sub; [exact H | lia | lia].
Qed.

(** * The kit's footprint *)
Definition DKF (RNG : footprint) (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)
  /\ Forall (fun r => rng RNG (fst r) (snd r)) (ZRF K S sp p zp ds)
  /\ Forall (fun r => win_shad_rng RNG (fst r) (snd r)) (tl (ZRF K S sp p zp ds))
  (* (B) NULL next_in (unit-d,         YES       ): only a non-empty input is in the footprint *)
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> rng RNG (zp_in zp) (arr_len (cs_input (ds_strm ds))))
  /\ (0 < arr_len (cs_input (ds_strm ds)) -> win_shad_rng RNG (zp_in zp) (arr_len (cs_input (ds_strm ds))))
  (* r2 (                ): the image's shadow, shadow_of img_lo .. shadow_of img_hi (the checksum tables' shadow
     that read_buf's crc32 reads lies in it) *)
  /\ rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).

Section KitF.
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
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).

Lemma dkf_open :
  rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ rng RNG (sp - K) K /\ rng RNG S ds6_SIZE /\ rng RNG W (2 * ws) /\ rng RNG PV (2 * ws)
  /\ rng RNG HD (2 * hs) /\ rng RNG PB PBL /\ rng RNG strm zsl_SIZE /\ rng RNG OUTB (OLEN0 + AV0)
  /\ win_shad_rng RNG S ds6_SIZE /\ win_shad_rng RNG W (2 * ws) /\ win_shad_rng RNG PV (2 * ws)
  /\ win_shad_rng RNG HD (2 * hs) /\ win_shad_rng RNG PB PBL /\ win_shad_rng RNG strm zsl_SIZE
  /\ win_shad_rng RNG OUTB (OLEN0 + AV0) /\ (0 < ILEN -> rng RNG INP ILEN) /\ (0 < ILEN -> win_shad_rng RNG INP ILEN).
Proof.
  destruct HF as (I & L1 & L2 & N1 & N2 & _). unfold ZRF in L1, L2. cbn [tl] in L2.
  repeat match goal with H : Forall _ (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H end.
  cbn [fst snd] in *. repeat match goal with |- _ /\ _ => split end; assumption.
Qed.

(* r2: the image's shadow *)
Lemma dkf_imgsh : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
Proof. destruct HF as (_ & _ & _ & _ & _ & IS). exact IS. Qed.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(** _tr_flush_bits from a walk whose sp is spc, in the footprint form (DeflKitA6a.call_bits6a) *)
Section BitsF.
Hypothesis TFBITS : tr_flush_bits_run6aF.

Lemma call_bits6aF : forall regs m1 m X (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' -> BINV PBL X -> ds_pending (tr_flush_bits X) <= PBL ->
  sp - K + FB_FRAME6a <= spc <= sp - FR ->
  getr regs 10 = zw S -> getr regs 1 = ra' -> getr regs 2 = zw spc ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f__tr_flush_bits) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ DI m1 m' (tr_flush_bits X) /\ AF m'
    /\ (forall r : reg, reg_in r FB_CLOB6a = false -> getr R r = getr regs r)
    /\ agree_out (Fbits6a S p ds spc) m m'.
Proof.
  intros regs m1 m X ra' spc HDI HAF Hret HBI Hroom Hspc P10 P1 P2.
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (wf_lbs _ HWF) as Wlbs. unfold FB_FRAME6a in Hspc.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & _). pose proof (proj1 RTC) as SB.
  pose proof dkf_open as (FI & FK & FS & _ & _ & _ & FP & _ & _ & FSw & _ & _ & _ & FPw & _).
  apartF 0%nat 1%nat Ap01. apartF 0%nat 5%nat Ap05.
  assert (HLc : BRH (Fbits6a S p ds spc) S p PBL).
  { pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (Ap1 & Ap2 & Ap3 & _). unfold BRH, Fbits6a.
    split; [exact Ap1|]. split; [exact Ap2|]. split; [exact Ap3|]. unfold ds6_SIZE, dsl_SIZE.
    split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|]. split; [apply sub_franges_here; lia|].
    apply sub_franges_later; apply sub_franges_here; lia. }
  assert (HCF : call_frame (Fbits6a S p ds spc) m S PB PBL spc FB_FRAME6a).
  { unfold call_frame, Fbits6a, FB_FRAME6a, dsl_SIZE. split; [lia|]. split.
    { do 2 apply sub_franges_later. apply sub_franges_here; lia. }
    split; [intros x Hx; apply MF; lia|]. split; lia. }
  destruct (TFBITS RNG (Fbits6a S p ds spc) m m S p PBL X ra' regs spc HLc Hret
              (BR_self s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc _ (Fbits6a S p ds spc) _ _ _ _ _ _ HB)
              HBI Hroom (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH) SB H1 H5 A1 A5
              ltac:(lia) HCF ltac:(unfold FB_FRAME6a, HIGHMEM_LO in *; lia) ltac:(lia) P10 P1 P2
              FI ltac:(eapply rng_sub; [exact FK | unfold FB_FRAME6a; lia | unfold FB_FRAME6a; lia])
              FS ltac:(apply wsr_shzK; [lia | unfold dsl_SIZE; lia | exact FSw]) FP
              ltac:(apply wsr_shzK; [lia | lia | exact FPw]))
    as (R & m' & Hms & HB' & Hfr). unfold A6A_TR_FLUSH_BITS in Hms. symex_pc_lit_in Hms.
  destruct (BR_back s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc
              (DeflKit6a.Fd S p zp ds sp K) (Fbits6a S p ds spc) mem S p PBL m m' X _ HB HB') as [HB2 Hag].
  { unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; unfold DeflKit6a.Fd, ZRF; cbn [in_franges];
      unfold ds6_SIZE, dsl_SIZE in *; lia. }
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB') as (_ & _ & _ & _ & _ & _ & _ & HGR').
  assert (FG : forall x, in_franges (Fbits6a S p ds spc) x -> in_franges (DeflKit6a.GDo S p zp ds sp K FR (ds_strm X)) x).
  { unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; unfold DeflKit6a.GDo; cbn [in_franges];
      unfold ds6_SIZE, dsl_SIZE in *; lia. }
  exists R, m'. split; [exact Hms|]. split; [| split; [| split; [exact Hfr | exact Hag]]].
  - pose proof (tr_flush_bits_nobits X) as En. unfold ds_nobits, ds_sizes in En.
    injection En as Ew Ep Eh Est Esz1 Esz2 Esz3 _ _.
    split; [exact HB2|]. split; [| rewrite Esz1, Esz2, Esz3; exact (conj Ews (conj Ehs Elbs))].
    rewrite Ew, Ep, Eh, Est.
    eapply (RZ_agree _ _ _ _ _ _ _ _ _ _ _ HH m1 m m' _ _ _ _ (Fbits6a S p ds spc) HR Hag); try exact HGR'.
    + exact FG.
    + unfold Fbits6a, FB_FRAME6a. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; [apply MS; exact Hx | apply MP; exact Hx | apply MF; lia].
    + apartF 1%nat 2%nat Ap12. apartF 2%nat 5%nat Ap25. apartF 0%nat 2%nat Ap02.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 3%nat Ap13. apartF 3%nat 5%nat Ap35. apartF 0%nat 3%nat Ap03.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 4%nat Ap14. apartF 4%nat 5%nat Ap45. apartF 0%nat 4%nat Ap04.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 6%nat Ap16. apartF 5%nat 6%nat Ap56. apartF 0%nat 6%nat Ap06.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 8%nat Ap18. apartF 5%nat 8%nat Ap58. apartF 0%nat 8%nat Ap08.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
    + apartF 1%nat 7%nat Ap17. apartF 5%nat 7%nat Ap57. apartF 0%nat 7%nat Ap07.
      unfold Fbits6a, FB_FRAME6a, ds6_SIZE, dsl_SIZE. intros x Hx [Hin|[Hin|[Hin|[]]]]; cbn in Hin; lia.
  - eapply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA (Fbits6a S p ds spc) (ds_strm X) m m' HAF Hag FG). lia.
Qed.
End BitsF.

(** __asan_memcpy(out + olen, pending_buf + pending_out, n), flush_pending's copy, in the footprint form
    (DeflKitA6a.call_amc6a) *)
Section AMemF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.

Lemma call_amc6aF : forall regs m1 m X (n : nat) (ra' : word) (spc : Z),
  DI m1 m X -> AF m -> ret_ok ra' ->
  0 <= ds_pending_out X -> ds_pending_out X + Z.of_nat n <= PBL ->
  Z.of_nat n <= cs_avail_out (ds_strm X) ->
  sp - K + AM_STK <= spc <= sp - FR ->
  getr regs 1 = ra' -> getr regs 2 = zw spc ->
  getr regs 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) ->
  getr regs 11 = zw (PB + ds_pending_out X) -> getr regs 12 = zw (Z.of_nat n) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrAU.f___asan_memcpy) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ agree_out [(spc - AM_STK, AM_STK)]
         (wbytes m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))))
            (fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n)) m'
    /\ getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 2 = zw spc
    /\ (forall r : reg, reg_in r asan_mem_clob = false -> getr R r = getr regs r)
    /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X n ra' spc HDI HAF Hret Hpo0 Hpo1 Hla Hspc P1 P2 P10 P11 P12.
  set (olen := Z.of_nat (length (cs_out_rev (ds_strm X)))) in *.
  set (bs := fbytes (arr_get (ds_pending_buf X)) (ds_pending_out X) n).
  pose proof HDI as (HB & HR & (Ews & Ehs & Elbs)). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol). pose proof HM as (_ & _ & _ & MF & HGR).
  pose proof HB as (_ & _ & _ & Hpb & Epbl & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof HAF as (RTC & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & TB & HI & WW & WPB & WOUT & WIN).
  pose proof HR as (_ & _ & _ & _ & _ & _ & (_ & HRD & _) & _).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 7 ltac:(lia)) as M7. unfold ZRF in M7. cbn [nth fst snd] in M7.
  pose proof dkf_open as (FI & FK & _ & _ & _ & _ & FP & _ & FO & _ & _ & _ & _ & FPw & _ & FOw & _).
  apartF 5%nat 7%nat Ap57. apartF 0%nat 7%nat Ap07. apartF 0%nat 5%nat Ap05.
  unfold amem_rng, SHB, HIGHMEM_LO in A0, A5, A7. unfold HIGHMEM_LO in HHI. unfold AM_STK in *.
  assert (HSW : stk_shz0 s6a_segs m spc 4096).
  { unfold stk_shz0 in *. eapply shz0_sub; [exact H8 | lia | lia | lia | lia]. }
  destruct (AMEMCPY RNG m regs (OUTB + olen) (PB + ds_pending_out X) n bs ra' spc
              ltac:(subst bs; apply (cells_rdn s6a_segs m PB PBL); [exact Hpb | lia | lia | lia | lia])
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros x Hx; apply HGR; apply M7; lia)
              ltac:(intros Hn; split;
                      [ apply shz0_shz; [lia | lia | eapply shz0_sub; [exact H5 | lia | lia | lia | lia]]
                      | split; [apply H7; lia|]; split;
                        [ apply (asan_win_rwin m PB PBL); [exact WPB | lia | lia | lia | lia]
                        | apply (asan_win_rwin m OUTB (OLEN0 + AV0)); [exact WOUT | lia | lia | lia | lia] ] ])
              RTC HMI ltac:(unfold HIGHMEM_LO, AM_STK; lia) ltac:(lia) HSW ltac:(intros x Hx; apply MF; unfold AM_STK in Hx; lia)
              ltac:(unfold AM_STK; lia) ltac:(unfold AM_STK; lia) Hret P1 P2 P10 P11 P12
              FI ltac:(eapply rng_sub; [exact FK | unfold AM_STK; lia | unfold AM_STK; lia])
              ltac:(eapply rng_sub; [exact FP | lia | lia]) ltac:(eapply rng_sub; [exact FO | lia | lia])
              ltac:(intros Hn; split; [eapply wsr_subK; [exact FPw | lia | lia | lia]
                                      | eapply wsr_subK; [exact FOw | lia | lia | lia]]))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HSW' & HGR' & HMI').
  replace (zw AddrAU.f___asan_memcpy) with ((waddr! AddrAU.f___asan_memcpy) : word) in Hms by (apply bv_eq; reflexivity).
  (* the window's shadow is zero before (memcpy writes outside it) and after, so only the window changed *)
  assert (HSW0 : stk_shz0 s6a_segs (wbytes m (zw (OUTB + olen)) bs) spc 4096).
  { unfold stk_shz0 in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    assert (AGW : agree_out [(OUTB + olen, Z.of_nat (length bs))] m (wbytes m (zw (OUTB + olen)) bs)).
    { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
    eapply shz0_agree; [exact AGW | | exact HSW].
    apply nogap_apart_shadow; [ | lia | lia | lia].
    intros x [Hx|[]]. unfold SHB, HIGHMEM_LO. lia. }
  exists R, m'. split; [exact Hms|]. split.
  - apply (stk_out_tighten _ _ spc 4096 Hag HSW0 HSW'); lia.
  - split; [exact R10|]. split; [exact R2|]. split; [exact Hfr|].
    intros x Hx. apply HGR'. exact Hx.
Qed.
End AMemF.

End KitF.
End FXG.
