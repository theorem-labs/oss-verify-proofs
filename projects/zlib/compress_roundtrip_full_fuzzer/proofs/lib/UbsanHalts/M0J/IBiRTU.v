(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IBiRTU - the U twin (UBSan round-trip image RtImageU) of plain live             (unit-d's RT-form compress
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IBiRT.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d            (M0 inflate bridge, the rt_iinit arm):           's rt_iinit_spec (ovl/gw ZL2W/RtM2ZDefs.v, with
   its        zinit_cells: next_in = 0 and avail_in = 0 in the pre), stated here at the RtEnvLX instance over rzc_spec
   (rt_iinit_specU, word for word but for the instance's names), from W5R's inflateInit2_ walk (rtw
   W5R/P/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_iinit.v, inflateInit2_proofR at
     windowBits 15) and IRepU.isr_init.
   NAMED premise, the pre's last conjunct: iwb = 15 (W5R's stream rep is windowBits 15 only; row N6 widens it).
   NEW file. *)
(* r2 (unit-d           ,           's adler split,        RtM2ZDefs         ): the stream's last 24 bytes are
   data_type, adler = 0, reserved in the pre (zinit_cellsU j52 jdt jrs); zinit_recast returns them as one cell. *)
(* 3-way (                  ,          ): live          (      ) + unit-d's pkg-adl-ud-r1          (the r2 above)
   +        's n7 rows [N7]: zinit_recast_ad hands rt_iinit_br the adler cell's 0 (HAD); unit-d signs. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Ceiling ubsan_halts.Lib.Exec ubsan_halts.Lib.Nodes
  ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Malloc.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZInst ubsan_halts.Spec.Monad
  ubsan_halts.Spec.ZHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RF_malloc_spec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_iinit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzRel Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg
  Core.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.TrLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IRepU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrEnvU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrProgU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrRTU.
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** the stream as run_init hands it to an init (          's zinit_cells): next_in = 0, avail_in = 0, then 52 bytes,
    zalloc = rt_zalloc, zfree = rt_zfree, opaque = NULL, data_type (8 bytes), adler = 0, reserved (8 bytes) *)
Definition zinit_cellsU (j52 jdt jrs : list byte) : list cell :=
  [C8 (wz 0); C4 (wz 0); CB 52 j52; C8 (wz (symaddr Symbols.Ubsan.s_rt_zalloc)); C8 (wz (symaddr Symbols.Ubsan.s_rt_zfree)); C8 (wz 0); CB 8 jdt; C8 (wz 0); CB 8 jrs].

(** RtM2MemDefs.iset_ok *)
Definition iset_okU (iwb : Z) : Prop :=
  iwb = 0 \/ 9 <= iwb <= 15 \/ -15 <= iwb <= -9 \/ iwb = 16 \/ 25 <= iwb <= 31 \/ iwb = 32 \/ 41 <= iwb <= 47.

(** [N7] W5N's band is the harness's whole set *)
Lemma iset_okU_w5 : forall iwb, iset_okU iwb -> W5W.U.Zn_ireset2_wb.iwb_w5 iwb.
Proof. intros iwb H. unfold iset_okU in H. unfold W5W.U.Zn_ireset2_wb.iwb_w5, W5W.U.Zn_ireset2_wb.iwb_zl. lia. Qed.

(** ** W5R's pre from the instance's: the 52 bytes are the public part's rest, the message and the state words *)
Lemma zinit_recast : forall m S j52 jdt jrs,
  rw_cells usegs m S (zinit_cellsU j52 jdt jrs) ->
  exists ti no ao to p1 p2 jmsg jstate j24,
    rw_cells usegs m S (zs_pub 0 0 ti no ao to p1 p2
                        ++ [C8 jmsg; C8 jstate; C8 (wz (symaddr Symbols.Ubsan.s_rt_zalloc)); C8 (wz (symaddr Symbols.Ubsan.s_rt_zfree)); C8 (wz 0); CB 24 j24]).
Proof.
  intros m S j52 jdt jrs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf zinit_cellsU] in WF.
  destruct WF as (_ & _ & L52 & _ & _ & _ & Ldt & _ & Lrs & _).
  destruct (le8_of_bytes (firstn 8 (skipn 4 j52))) as (ti & _ & Eti); [rewrite length_firstn, length_skipn; lia|].
  destruct (le8_of_bytes (firstn 8 (skipn 12 j52))) as (no & _ & Eno); [rewrite length_firstn, length_skipn; lia|].
  destruct (le4_of_bytes (firstn 4 (skipn 20 j52))) as (ao & _ & Eao); [rewrite length_firstn, length_skipn; lia|].
  destruct (le8_of_bytes (firstn 8 (skipn 28 j52))) as (to & _ & Eto); [rewrite length_firstn, length_skipn; lia|].
  destruct (le8_of_bytes (firstn 8 (skipn 36 j52))) as (zm & _ & Em); [rewrite length_firstn, length_skipn; lia|].
  destruct (le8_of_bytes (firstn 8 (skipn 44 j52))) as (zs & _ & Es); [rewrite length_firstn, length_skipn; lia|].
  exists ti, no, ao, to, (firstn 4 j52), (firstn 4 (skipn 24 j52)), (wz zm), (wz zs), (jdt ++ le8 (wz 0) ++ jrs).
  eapply rw_cells_recast; [exact H| |].
  - unfold zs_pub. cbn [app cells_wf cell_wf].
    pose proof (cbytes_length (C8 (wz 0)) I) as L8. cbn [cbytes csize] in L8.
    rewrite !length_firstn, !length_skipn, !length_app. repeat split; lia.
  - unfold zs_pub, zinit_cellsU. cbn [app cells_bytes cbytes].
    rewrite Eti, Eno, Eao, Eto, Em, Es, !app_nil_r.
    do 52 (destruct j52 as [|? j52]; [cbn in L52; lia|]). destruct j52; [|cbn in L52; lia].
    reflexivity.
Qed.

(** [N7] zinit_recast with the adler cell's 0 kept: the CB 24 cell's bytes 8..15 are le8 0 (inflateInit2_stmtW's
    adler premise; raw's inflateReset leaves the adler alone) *)
Lemma zinit_recast_ad : forall m S j52 jdt jrs,
  rw_cells usegs m S (zinit_cellsU j52 jdt jrs) ->
  exists ti no ao to p1 p2 jmsg jstate j24,
    rw_cells usegs m S (zs_pub 0 0 ti no ao to p1 p2
                        ++ [C8 jmsg; C8 jstate; C8 (wz (symaddr Symbols.Ubsan.s_rt_zalloc)); C8 (wz (symaddr Symbols.Ubsan.s_rt_zfree)); C8 (wz 0); CB 24 j24])
    /\ firstn 8 (skipn 8 j24) = le8 (wz 0).
Proof.
  intros m S j52 jdt jrs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf zinit_cellsU] in WF.
  destruct WF as (_ & _ & L52 & _ & _ & _ & Ldt & _ & Lrs & _).
  assert (L8 : length (le8 (wz 0)) = 8%nat) by reflexivity.
  destruct (le8_of_bytes (firstn 8 (skipn 4 j52))) as (ti & _ & Eti); [rewrite length_firstn, length_skipn; lia|].
  destruct (le8_of_bytes (firstn 8 (skipn 12 j52))) as (no & _ & Eno); [rewrite length_firstn, length_skipn; lia|].
  destruct (le4_of_bytes (firstn 4 (skipn 20 j52))) as (ao & _ & Eao); [rewrite length_firstn, length_skipn; lia|].
  destruct (le8_of_bytes (firstn 8 (skipn 28 j52))) as (to & _ & Eto); [rewrite length_firstn, length_skipn; lia|].
  destruct (le8_of_bytes (firstn 8 (skipn 36 j52))) as (zm & _ & Em); [rewrite length_firstn, length_skipn; lia|].
  destruct (le8_of_bytes (firstn 8 (skipn 44 j52))) as (zs & _ & Es); [rewrite length_firstn, length_skipn; lia|].
  exists ti, no, ao, to, (firstn 4 j52), (firstn 4 (skipn 24 j52)), (wz zm), (wz zs), (jdt ++ le8 (wz 0) ++ jrs).
  split.
  - eapply rw_cells_recast; [exact H| |].
    + unfold zs_pub. cbn [app cells_wf cell_wf].
      rewrite !length_firstn, !length_skipn, !length_app, L8. repeat split; lia.
    + unfold zs_pub, zinit_cellsU. cbn [app cells_bytes cbytes].
      rewrite Eti, Eno, Eao, Eto, Em, Es, !app_nil_r.
      do 52 (destruct j52 as [|? j52]; [cbn in L52; lia|]). destruct j52; [|cbn in L52; lia].
      reflexivity.
  - rewrite skipn_app, (skipn_all2 jdt) by lia. rewrite Ldt, Nat.sub_diag. cbn [app skipn].
    rewrite firstn_app, L8, Nat.sub_diag, firstn_all2 by lia. cbn [firstn]. apply app_nil_r.
Qed.

Section Bi.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** ** the env with no stream block yet *)
Lemma env_split0 : forall (c : rt_cl) s m (O : list (NoAsan.ZL2.RtMSpec.gptr * Z)) sp tp lo,
  rt_env c s m O sp tp lo ->
  (exists errv, ubsan_halts.W5U.U.Zlib_iface.lx_env m s [] (map rblk O ++ rc_lb c) sp tp (rc_b c) lo errv (rc_canary c))
    /\ lo <= bv_unsigned sp.
Proof. intros c s m O sp tp lo ((errv & HP & REST) & LO). split; [exists errv; split; [exact HP| exact REST]| exact LO]. Qed.

Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win).
Variable iistk : Z.
Hypothesis IISTK : iistk = Z_INFLATEINIT_STACK.

Local Notation call := (call_contract usegs rt_env rt_frame).

(**           's rt_iinit_spec at this instance; [N7] no named premise left: the band is iset_okU's whole set *)
Definition rt_iinit_specU : Prop :=
  forall (O : list (NoAsan.ZL2.RtMSpec.gptr * Z)) (S iwb : Z),
  call Z_INFLATEINIT2_ iistk O (zc_iinit z iwb) [(S, S + 112)] (fp_of NoAsan.ZL2.RtMSpec.gaddr O)
    (fun r => if fst r =? 0 then O ++ isown (snd r) else O)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       a0 = wz S /\ a1 = wz iwb /\ a2 = wz (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x125)%Z) /\ a3 = wz 112
       /\ (exists j52 jdt jrs, rw_cells usegs m S (zinit_cellsU j52 jdt jrs))
       /\ bv_unsigned sp <= S /\ S + 112 <= 2 ^ 64 /\ - 2 ^ 31 <= iwb < 2 ^ 31 /\ iset_okU iwb
       /\ (rt_client c s sp S 112 /\ S mod 8 = 0))   (* [N7] the named premise (was iwb = 15; [C] / [ZG] / [N4b] Zn_ireset2_wb.iwb_w5)
                                                    is gone: iwb_w5 is iset_okU's set (iset_okU_w5) *)
    (fun r s' m' a0' =>
       a0' = rwintU (fst r) /\ - 2 ^ 31 <= fst r < 2 ^ 31
       /\ (fst r = 0 -> isr (snd r) m' S /\ zc_itin z (snd r) = 0 /\ zc_itout z (snd r) = 0
                       /\ exists (nout aout : Z) (p1 p2 : list byte),
                            rw_cells usegs m' S (zs_pub 0 0 (zc_itin z (snd r)) nout aout (zc_itout z (snd r)) p1 p2))
       /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])).

(** rzc_spec's inflateInit2 arm at windowBits 15 is W5R's program, then the model's answer *)
Lemma iinit_prog15 :
  zc_iinit z 15 = mbind iinit_progR (fun pj => mret (0, iW (snd pj) (fst pj) 15)).
Proof.
  unfold NoAsan.ZL2.RtMSpec.rzc_spec, iinit_progR. cbn [zc_iinit].
  transitivity (mbind (zalloc_s' 7176) (fun p : zgptr => mbind (mpick 7176) (fun j => mret (0, iW j p 15)))).
  - reflexivity.
  - rewrite (mbind_assoc_u (zalloc_s' 7176)). apply f_equal. apply functional_extensionality. intros p.
    cbv beta. rewrite (mbind_assoc_u (mpick 7176)). reflexivity.
Qed.

(** [C] the zlib band is iwb_okb's (RtMSpec): rzc_spec's arm takes the OK branch *)
Lemma iwb_okb_zl : forall iwb, W5W.U.Zn_ireset2_wb.iwb_w5 iwb ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.iwb_okb iwb = true.
Proof.
  intros iwb H. w5_split H iwb; reflexivity.
Qed.

(** [C] rzc_spec's inflateInit2 arm at a zlib windowBits is W5N's program, then the model's answer *)
Lemma iinit_prog_wb : forall iwb, W5W.U.Zn_ireset2_wb.iwb_w5 iwb ->
  zc_iinit z iwb = mbind iinit_progR (fun pj => mret (0, iW (snd pj) (fst pj) iwb)).
Proof.
  intros iwb HB. unfold NoAsan.ZL2.RtMSpec.rzc_spec, iinit_progR. cbn [zc_iinit]. rewrite (iwb_okb_zl iwb HB).
  transitivity (mbind (zalloc_s' 7176) (fun p : zgptr => mbind (mpick 7176) (fun j => mret (0, iW j p iwb)))).
  - reflexivity.
  - rewrite (mbind_assoc_u (zalloc_s' 7176)). apply f_equal. apply functional_extensionality. intros p.
    cbv beta. rewrite (mbind_assoc_u (mpick 7176)). reflexivity.
Qed.

Theorem rt_iinit_br : rt_iinit_specU.
Proof using CE__ RN__ cu u2win iistk IISTK.
  unfold rt_iinit_specU, call_contract.
  intros O S iwb.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & -> & -> & -> & (j52 & jdt & jrs & ZI) & SPS & S64 & RIWB & IOK & (CLI & S8)).   (* [C] *)
  pose proof (iset_okU_w5 iwb IOK) as HB.   (* [N7] *)
  destruct (env_split0 c s m O sp tp lo ENV) as ((errv & ENV') & LOSPe).
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
  assert (SIF : strm_in_frame sp S (rc_b c)).
  { apply (strm_frame c s m _ sp lo S HP); [| exact LOC| exact LOSPe| exact CLI| exact SPS| exact S8].
    intros b Hb. cbn [app]. apply in_or_app. right. exact Hb. }
  destruct (zinit_recast_ad m S j52 jdt jrs ZI) as (ti & no & ao & to & p1 & p2 & jmsg & jstate & j24 & ZS & HAD).   (* [N7] *)
  (* [C] W5N's inflateInit2_ at the zlib band (Zn_iinit_wb) *)
  pose proof (W5W.U.Zn_iinit_wb.inflateInit2_proofW rmalloc_spec RHEAP_frame_proof RHEAP_block_range_proof
    RHEAP_blocks_nodup_proof
                RHEAP_blocks_disjoint_proof) as W5.
  unfold W5W.U.Zn_iinit_wb.inflateInit2_stmtW in W5.
  specialize (W5 iwb ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz iwb) (wz (symaddr (Symbols.Ubsan.Sec.s_rodata + 0x125)%Z)) (wz 112) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F fc m s (map rblk O ++ rc_lb c) S 0 0 ti no ao to p1 p2 jmsg jstate j24 lo (rc_b c) errv (rc_canary c)
                 HB ENV' ZS HAD SIF ltac:(rewrite <- IISTK; exact LOSP) SP16 FRM eq_refl eq_refl eq_refl eq_refl).
  rewrite (iinit_prog_wb iwb HB).
  eapply implM_bind; [exact W5|].
  intros r s' ms' POST. destruct r as [[p A] j].
  apply implM_ret. apply evt_done.
  unfold W5W.U.Zn_iinit_wb.iinitW_post in POST.
  destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & junk & POST).
  destruct POST as (EMS & EJ & LJ & PENV & EA0 & PUB' & HR & HI & HT & HPA).
  destruct PENV as ((errv2 & ENV2) & FRM2 & PRES & ESO & EFA).
  subst j.
  pose proof (isr_init_wb iwb (p, A) junk m' S HB HR HI HT HPA) as ISR1.
  unfold gz_post.
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'.
  split; [exact EMS|]. split; [exact FRM2|].
  split.
  { cbn [fst snd Z.eqb]. apply (env_join c s' m' O (iW (map bv_unsigned junk) (p, A) iwb) sp tp lo errv2);
      [cbn; intros NE; exfalso; apply NE; reflexivity| exact ENV2| exact LOSPe]. }
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros av (NX & HCL). split; [exact NX|].
    destruct HCL as [Hs|[(b & Hb & Hr)|Hst]];
      [left; exact Hs| right; left; exists b; split; [apply lb_caller; exact Hb| exact Hr]| right; right; exact Hst]. }
  split.
  { unfold keeps. intros xw Hx.
    pose proof (bv_unsigned_in_range 64 xw) as RX. unfold bv_modulus in RX. cbn in RX.
    set (av := bv_unsigned xw) in *.
    destruct (fp_in O av Hx) as (q & Hq & Hr). destruct q as [[qb qa] qn].
    assert (HqL : In (rblk ((qb, qa), qn)) (map rblk O ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    pose proof (RHEAP_block_range_proof _ _ _ _ HP HqL) as (_ & _ & _ & QC & _).
    unfold rblk, NoAsan.ZL2.RtMSpec.gaddr in QC, Hr. cbn [blk_addr blk_size fst snd] in QC, Hr.
    rewrite <- (wa_unsigned_id xw). apply (PRES av); [lia|].
    split.
    - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. intros [HS|[]]. lia.
    - right. left. exists (rblk ((qb, qa), qn)). split; [exact HqL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta iota zeta. cbn [fst snd].
  split; [rewrite EA0; reflexivity|].
  split; [lia|].
  split.
  { intros _. split; [exact ISR1|].
    assert (ET0 : zc_itin z (iW (map bv_unsigned junk) (p, A) iwb) = 0)
      by (unfold NoAsan.ZL2.RtMSpec.rzc_spec; cbn [zc_itin]; unfold IRealS.i_tin; rewrite Core.ZL2.I3Init.iW_z;
        reflexivity).   (* [C] *)
    assert (EO0 : zc_itout z (iW (map bv_unsigned junk) (p, A) iwb) = 0)
      by (unfold NoAsan.ZL2.RtMSpec.rzc_spec; cbn [zc_itout]; unfold IRealS.i_tout; rewrite Core.ZL2.I3Init.iW_z;
        reflexivity).
    rewrite ET0, EO0. split; [reflexivity|]. split; [reflexivity|].
    exists no, ao, p1, p2. exact PUB'. }
  destruct ISR1 as (x1 & s_z1 & ZR1 & _).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.zr_i_def_stream m' S _ x1 ZR1) as (j64 & J64).
  assert (ALL : rw_cells usegs m' S (zs_pub 0 0 0 no ao 0 p1 p2 ++ [CB 64 j64])).
  { apply (proj2 (Malloc_ifaceP.rw_cells_app usegs m' S _ _)). split; [exact PUB'| exact J64]. }
  destruct (rw_cells_forget usegs m' _ _ ALL) as (jj & Hj). exists jj. exact Hj.
Qed.

End Bi.
