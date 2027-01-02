(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IBrRT2U - the U twin (UBSan round-trip image RtImageU) of plain live              (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            ((R'),           s3:           's ovl/mr RtM2ZDefs r10): the room's whole block's writability
  [wr_at usegs m (NoAsan.ZL2.RtMSpec.gaddr pq) kq] ends the pre and the post (                ). *)
(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IBrRT2.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d            (W6 restate,          ): copy of              md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (1 refs); flush bound 0..4 -> 0..6 (0). *)
(* unit-d            (W6 + the next_in = NULL case): no named premises; the input premise's P = 0 case goes to
   Zr_infl_rgM's P = 0 disjunct, and the flush bound is the pre's own 0 <= fl <= 6. *)
(* unit-d            (M0 inflate bridge, the rt_inflate arm): the theorem. IBrRT holds the statement and the helpers.
   NEW file. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.NumLia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Ceiling ubsan_halts.Lib.Exec ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Malloc.Malloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Stdio ubsan_halts.Spec.Prog ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZInst ubsan_halts.Spec.Monad
  ubsan_halts.Spec.ZHarness.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zs_rtz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_fl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_rg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_infl_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5W.U.Zr_closed_rgM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5W.U.Zg_inflate_mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzRel Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtWrBytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.TrLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.TrCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import NoAsan.M0J.IStepK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IRepU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.IWb15.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrEnvU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrProgU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrRTU.
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** [C] 1 << w as the spec model computes it (mul32 / shl32 over wrap32) is 2 ^ w at the window bits SRNGq allows *)
Lemma mul32_shl_pow : forall w, w = 0 \/ 8 <= w <= 23 -> ubsan_halts.ZlibSpec.zmodel.ZIface.mul32
  (ubsan_halts.ZlibSpec.zmodel.ZIface.shl32 1 w) 1 = 2 ^ w.
Proof.
  intros w H. assert (R : 0 <= w <= 23) by lia.
  assert (B : 0 <= 2 ^ w < 2 ^ 32) by (split; [apply Z.pow_nonneg; lia| apply Z.pow_lt_mono_r; lia]).
  unfold ubsan_halts.ZlibSpec.zmodel.ZIface.mul32, ubsan_halts.ZlibSpec.zmodel.ZIface.shl32,
    ubsan_halts.ZlibSpec.zmodel.ZIface.wrap32. change 4294967295 with (Z.ones 32).
  rewrite Z.shiftl_1_l by lia. rewrite !Z.land_ones by lia. rewrite Z.mul_1_r.
  repeat rewrite (Z.mod_small (2 ^ w) (2 ^ 32)) by exact B. reflexivity.
Qed.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2L.RtEnvLawsU.
Local Definition rd_or0U (m : mem) (Q : Z) (i : nat) : byte :=
  match mrd usegs m (wa (Q + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end.

Lemma wr_at_bytesU : forall (m : mem) Q n, 0 <= n -> wr_at usegs m Q n ->
  exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at usegs m Q bs.
Proof.
  intros m Q n Hn (HQ & Hhi & HW).
  exists (map (rd_or0U m Q) (seq 0 (Z.to_nat n))).
  rewrite length_map, length_seq, Z2Nat.id by exact Hn. split; [reflexivity|].
  split; [exact HQ|]. split; [rewrite length_map, length_seq, Z2Nat.id by exact Hn; exact Hhi|].
  intros i Hi. rewrite length_map, length_seq in Hi.
  rewrite nth_error_map, (nth_error_nth' (seq 0 (Z.to_nat n)) 0%nat) by (rewrite length_seq; exact Hi).
  rewrite seq_nth by exact Hi. cbn [option_map]. rewrite Nat.add_0_l. unfold rd_or0U.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2L.RtEnvLawsU.wview_mrd_r m (wa (Q +
    Z.of_nat i))) as [b Hb]; [apply HW; lia|].
  rewrite Hb. reflexivity.
Qed.

Lemma wr_at_u8arrU : forall (m : mem) Q n, 0 <= n -> wr_at usegs m Q n ->
  exists old : list Z, Z.of_nat (length old) = n
    /\ u8arr usegs m Q (map (fun x => Z_to_bv 8 x) old) /\ Forall (fun x => 0 <= x < 256) old.
Proof.
  intros m Q n Hn HW. destruct (wr_at_bytesU m Q n Hn HW) as (bs & Hl & Hb).
  assert (E : map (fun x => Z_to_bv 8 x) (map (fun b : byte => bv_unsigned b) bs) = bs).
  { rewrite map_map. rewrite <- (map_id bs) at 2. apply map_ext. intros b.
    apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. }
  exists (map (fun b : byte => bv_unsigned b) bs). rewrite length_map. split; [exact Hl|].
  rewrite E. split; [split; [exact Hb| rewrite Hl; exact HW]|].
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia.
Qed.

Lemma isr_headU : forall i m S, isr i m S -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_head (IRealS.ii_x i) = 0.
Proof.
  intros i m S (x & s_z & ZR & HR & _).
  destruct ZR as (s_a & L & w & sp_ & ES & EL & HWa & _ & IRa & _ & PA).
  destruct HR as (IRz & _ & ETR & _).
  unfold ubsan_halts.ZG.ZTaintI.IREL, ubsan_halts.ZG.RefInflateEqU.ICALL, ubsan_halts.ZG.RefInflateEqD.IEQ in IRa, IRz.
    cbv zeta in IRa, IRz.
  destruct IRa as (((_ & _ & _ & _ & _ & _ & _ & HDa & _) & _) & _).
  destruct IRz as (((_ & _ & _ & _ & _ & _ & _ & HDz & _) & _) & _).
  destruct PA as [[(_ & _ & PH & _)|(_ & _ & PH & _)] _].
  all: rewrite <- ETR; cbn [trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_head]; lia.
Qed.


Section Br2.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win).
Variable istk : Z.
Hypothesis ISTK : istk = Z_INFLATE_STACK.
Hypothesis ZFACTS : zfacts.

Theorem rt_inflate_br : rt_inflate_specU cu u2win istk.
Proof using All.
  unfold rt_inflate_specU, call_contract.
  intros O1 O2 pq kq is S P Q room fl iin p1 p2.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & -> & ISR & PUB & BYT & BYTF & INO & PQ1 & PQ2 & WR & SPS & RIN & RRM & RFL6 & P0 & P64 & Q0 & Q64
                   & NPIN & (CLI & S8) & WPQ).
  pose proof (isr_facts is m S ISR) as (WB15 & WLEN).
  destruct (env_split c s m (O1 ++ (pq, kq) :: O2) is sp tp lo WLEN ENV) as ((errv & ENV') & LOSPe).
  pose proof ISR as (x & s_z & ZRi & HR2 & HWz).
  pose proof HR2 as (IRz & ATz & ETR & EZS & SINVi & ZRNG).
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & _ & _ & _ & LOC & _).
  (* the totals at entry *)
  assert (ETI : zc_itin z is = i_total_in the_zapi x).
  { unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_itin]. unfold IRealS.i_tin. rewrite <- EZS. unfold the_zapi. cbn
    [i_total_in ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_in]. reflexivity. }
  assert (ETO : zc_itout z is = i_total_out the_zapi x).
  { unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_itout]. unfold IRealS.i_tout. rewrite <- EZS. unfold the_zapi. cbn
    [i_total_out ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_out]. reflexivity. }
  assert (RTI : 0 <= i_total_in the_zapi x < 2 ^ 64).
  { rewrite <- ETI. unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_itin]. unfold IRealS.i_tin. destruct ZRNG as (R1 & _).
    exact R1. }
  assert (RTO : 0 <= i_total_out the_zapi x < 2 ^ 64).
  { rewrite <- ETO. unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_itout]. unfold IRealS.i_tout. destruct ZRNG as (_ & R2 &
    _). exact R2. }
  (* the frame, the input's block, the room's block, their separation, the room's bytes *)
  assert (SIF : strm_in_frame sp S (rc_b c)).
  { apply (strm_frame c s m _ sp lo S HP); [| exact LOC| exact LOSPe| exact CLI| exact SPS| exact S8].
    intros b Hb. apply in_or_app. right. apply lb_caller. exact Hb. }
  assert (INC : P = 0 /\ Z.of_nat (length iin) = 0
                \/ exists b, In b (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c) /\ blk_addr b <= P
                          /\ P + Z.of_nat (length iin) <= blk_addr b + blk_size b).
  { destruct INO as [E0|((p & k & Hpk & A1 & A2) & _)].
    - destruct (NPIN E0) as [EP|((p & k & Hpk & A1 & A2) & _)].
      + left. subst iin. split; [exact EP| reflexivity].
      + right. exists (rblk (p, k)). split; [apply lb_other; exact Hpk|]. subst iin.
        unfold rblk, NoAsan.ZL2.RtMSpec.gaddr in *. cbn [blk_addr blk_size fst snd length Z.of_nat] in *. lia.
    - right. exists (rblk (p, k)). split; [apply lb_other; exact Hpk|]. unfold rblk, NoAsan.ZL2.RtMSpec.gaddr, rlen in
      *. cbn [blk_addr blk_size fst snd] in *. lia. }
  assert (INU : exists b, In b (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c) /\ blk_addr b <= Q /\ Q + room <= blk_addr b + blk_size b).
  { exists (rblk (pq, kq)). split; [apply lb_room|]. unfold rblk, NoAsan.ZL2.RtMSpec.gaddr in *. cbn [blk_addr blk_size
    fst snd]. lia. }
  assert (SEPCU : Q + room <= P \/ P + Z.of_nat (length iin) <= Q).
  { destruct INO as [E0|(_ & SEP)].
    - destruct (NPIN E0) as [EP|(_ & SEP)]; subst iin; cbn [length Z.of_nat]; lia.
    - unfold rlen in SEP. lia. }
  destruct (wr_at_u8arrU m Q room ltac:(lia) WR) as (old & LOLD & UARR & OLDF).
  (* W5R's statement at this call *)
  pose proof (inflate_closedGR_PM RI eq_refl) as W5. unfold inflate_stmtGR_PM in W5.
  specialize (W5 fl ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F fc m s (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c) S P Q iin old x room
                 (option_map fst (IRealS.ii_w is)) (iw_addr is) (fst (IRealS.ii_s is)) (NoAsan.ZL2.RtMSpec.gaddr
                   (IRealS.ii_s is)) p1 p2 lo (rc_b c) errv (rc_canary c)).
  rewrite ETI, ETO in PUB.
  (* [C] W5N's statement names the stream's window size i_wsz x; the bridge's block list names 2 ^ wbits of the spec state
     (route (A): trIS s_z = ii_x is, and IREL's wbits) *)
  assert (EWS : i_wsz x = 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x is)).
  { unfold i_wsz, iwsz. rewrite <- ETR. cbn [trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits].
    pose proof IRz as IR0. unfold ubsan_halts.ZG.ZTaintI.IREL, ubsan_halts.ZG.RefInflateEqU.ICALL,
      ubsan_halts.ZG.RefInflateEqD.IEQ in IR0. cbv zeta in IR0.
    destruct IR0 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB0 & _) & _) & _). f_equal. first [exact WB0 | symmetry; exact WB0]. }
  unfold iblks in ENV', ZRi. rewrite <- EWS in ENV', ZRi.
  specialize (W5 ltac:(lia) ENV' PUB ZRi INC).
  specialize (W5 ltac:(unfold u8ro; rewrite ubsan_halts.Z.ZIface.arr_len_of_list, Zg_inflate_mem.av8_of_list; exact BYT)
    BYTF INU UARR LOLD).
  specialize (W5 (proj1 RTI) (proj2 RTI) ltac:(unfold rlen in RIN; exact (proj2 RIN)) RRM (proj1 RTO) (proj2 RTO) SEPCU SIF
                 ltac:(rewrite <- ISTK; exact LOSP) SP16 FRM eq_refl eq_refl).
  (* route (A)'s call facts, and the window the call asks for *)
  assert (HOK : IRealS.izc_ok iin room = true).
  { unfold IRealS.izc_ok. unfold rlen in RIN. apply andb_true_iff. split; [apply andb_true_iff; split|].
    - apply Z.ltb_lt. lia.
    - apply Z.leb_le. lia.
    - apply Z.ltb_lt. lia. }
  assert (HC : IRealS.izc is iin room = trZC (ubsan_halts.Z.ZApiInst.zi_zcall (pad_in x iin) x
    (ubsan_halts.Z.ZIface.zlength iin) room)).
  { rewrite (zcallP_fl iin x room (proj1 RTI)). unfold IRealS.izc, zi_zcallP, trZC. cbn [ubsan_halts.Z.ZIface.zc_input
    ubsan_halts.Z.ZIface.zc_avail_out ubsan_halts.Z.ZIface.zc_strm].
    rewrite (bytes_mod_id iin BYTF), EZS. reflexivity. }
  assert (HZC : ubsan_halts.Z.RefInflateEqS.ZC (ubsan_halts.Z.ZApiInst.zi_zcall (pad_in x iin) x
    (ubsan_halts.Z.ZIface.zlength iin) room)).
  { rewrite (zcallP_fl iin x room (proj1 RTI)). unfold ubsan_halts.Z.RefInflateEqS.ZC, zi_zcallP. cbn
    [ubsan_halts.Z.ZIface.zc_input ubsan_halts.Z.ZIface.zc_avail_out].
    unfold ubsan_halts.Z.ZIface.zlength, rlen in *. split; [lia|]. split; [lia| exact BYTF]. }
  (* [C] the size the call asks for is the window W5N's statement grants (i_wszP): 2 ^ wbits of the state the call ends
     in, in both models (IWb15.ask_n_wbits; route (A)'s tr_inflate_p; IREL's wbits); wbits <= 23 (SRNGq) *)
  assert (ASZ : forall n, snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
    ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x is) (IRealS.izc is iin room) fl) = Some n ->
                n = i_wszP fl iin x room).
  { intros n EA.
    pose proof (call_cpre is x s_z iin room (pad_in x iin) (ubsan_halts.Z.ZIface.zlength iin) room HR2 HOK HC HZC) as
      CP.
    pose proof (tr_inflate_p (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) s_z (ubsan_halts.Z.ZApiInst.zi_zcall
      (pad_in x iin) x (ubsan_halts.Z.ZIface.zlength iin) room) fl CP) as (_ & TR).
    assert (NN : ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true <> None) by (unfold ubsan_halts.ZG.ZTaintI.wans_g;
      discriminate).
    specialize (TR (or_introl NN)).
    pose proof (ask_n_wbits (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) (IRealS.ii_x is) (IRealS.izc is iin room)
      fl n EA) as N1.
    rewrite <- ETR, HC in N1. rewrite TR in N1. cbn [fst trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits] in N1.
    pose proof HR2 as (HIR & HT & _ & _ & HSI & HG).
    destruct (izc_facts is iin room HOK HG) as [ZC N4].
    rewrite <- ETR in HSI. rewrite HC in ZC, N4.
    pose proof (spec_post (ubsan_halts.ZG.ZTaintI.wans_g (fun _ => 0) true) (trIS s_z) (trZC
      (ubsan_halts.Z.ZApiInst.zi_zcall (pad_in x iin) x (ubsan_halts.Z.ZIface.zlength iin) room)) fl HSI ZC N4)
      as [[[[SR _] _] _] _].
    rewrite TR in SR. cbn [fst] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & WRB & _). cbn [trIS
      ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits] in WRB.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_infl_fl.zi_stepG_fl fl s_z x
      (pad_in x iin) (ubsan_halts.Z.ZIface.zlength iin) room (fun _ => 0) true HIR HT HZC) as (s_c' & EZ & IR1 & _).
    cbv zeta in EZ, IR1.
    unfold i_wszP. rewrite (zi_inflateP_fl fl iin x room true (proj1 RTI)). change (Z.ZIface.zlength iin) with
      (ubsan_halts.Z.ZIface.zlength iin). rewrite EZ. cbn [fst].
    unfold i_wsz, iwsz. cbn [ubsan_halts.Z.ZApiInst.iz_s].
    unfold ubsan_halts.ZG.ZTaintI.IREL, ubsan_halts.ZG.RefInflateEqU.ICALL, ubsan_halts.ZG.RefInflateEqD.IEQ in IR1. cbv
      zeta in IR1.
    destruct IR1 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB1 & _) & _) & _). cbn [ubsan_halts.Z.ZApiInst.iz_s] in WB1.
    first [rewrite <- WB1 | rewrite WB1]. rewrite N1. apply mul32_shl_pow. exact WRB. }
  assert (ASK : NoAsan.ZL2.RtMSpec.iask is iin room fl = if i_wantsP fl iin x room (option_map fst (IRealS.ii_w is))
    then Some (i_wszP fl iin x room) else None).
  { rewrite iask_eq. unfold iaskL. rewrite HOK. unfold i_wantsP.
    destruct (IRealS.ii_w is) as [pw|] eqn:EW; cbn [negb option_map].
    - rewrite andb_false_r. reflexivity.
    - rewrite andb_true_r. rewrite (zi_wantsP_fl fl iin x room (proj1 RTI)).
      pose proof (ask_agree is x s_z iin room fl (pad_in x iin) (ubsan_halts.Z.ZIface.zlength iin) room HR2 HOK HC HZC
        (fun _ => 0)) as (AG & _).
      destruct (snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
        ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x is) (IRealS.izc is iin room) fl)) as [n|]
        eqn:EA.
      + rewrite (ASZ n eq_refl). rewrite (proj1 AG ltac:(discriminate) :
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_infl_fl.zi_wantsG_fl fl (pad_in x iin) x
        (ubsan_halts.Z.ZIface.zlength iin) room = true). reflexivity.   (* [C] was ask15 (32768); ASZ's premise is
        destructed with EA's term *)
      + destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_infl_fl.zi_wantsG_fl fl
        (pad_in x iin) x (ubsan_halts.Z.ZIface.zlength iin) room) eqn:EWW; [|reflexivity].
        exfalso. exact ((proj2 AG EWW) eq_refl). }
  (* the room's block: in the env's list, in range, apart from the other blocks *)
  assert (RROOM : rblock_range (snd pq) kq).
  { exact (RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply lb_room)). }
  assert (RAPART : forall b, In b (iblks is ++ map rblk (O1 ++ O2) ++ rc_lb c) ->
                     blk_addr b + blk_size b <= snd pq \/ snd pq + kq <= blk_addr b).
  { intros b Hb. exact (room_apart s m (iblks is) (rc_lb c) O1 O2 pq kq b HP Hb). }
  (* the post, from W5R's at the same model result (route (A)'s step) *)
  assert (POSTOK : forall (a : option (NoAsan.ZL2.RtMSpec.gptr * list Z)) s' ms',
    (i_wantsP fl iin x room (option_map fst (IRealS.ii_w is)) = true -> exists g0 wj0, a = Some (g0, wj0)) ->
    (i_wantsP fl iin x room (option_map fst (IRealS.ii_w is)) = false -> a = None) ->
    inflate_postGR_P RI fl ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s
      (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c) S P Q iin old x room
      (option_map fst (IRealS.ii_w is)) (iw_addr is) (fst (IRealS.ii_s is)) (NoAsan.ZL2.RtMSpec.gaddr (IRealS.ii_s is))
        lo (rc_b c) (rc_canary c) m a s' ms' ->
    gz_post usegs rt_env rt_frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [(S, S + 112)]
      ((P, P + rlen iin) :: fp_of NoAsan.ZL2.RtMSpec.gaddr (O1 ++ O2))
      (fun r : Z * zIS z * Z * list Z => (O1 ++ (pq, kq) :: O2) ++ isown (snd (fst (fst r))))
      (fun (r : Z * zIS z * Z * list Z) (_ : PState) (m' : mem) (a0' : word) =>
         let '(rc, is1, used, outb) := r in
         a0' = rwintU rc /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ isr is1 m' S
         /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> zc_itin z is1 = (zc_itin z is + used) mod 2 ^ 64)
         /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> zc_itout z is1 = (zc_itout z is + rlen outb) mod 2 ^ 64)
         /\ (exists p1' p2' : list byte,
               rw_cells usegs m' S (zs_pub (P + used) (rlen iin - used) (zc_itin z is1) (Q + rlen outb) (room - rlen outb)
                                         (zc_itout z is1) p1' p2'))
         /\ bytes_at usegs m' Q (zbytesU outb) /\ Forall (fun x => 0 <= x < 256) outb
         /\ 0 <= used <= rlen iin /\ rlen outb <= room /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])
         /\ wr_at usegs m' (NoAsan.ZL2.RtMSpec.gaddr pq) kq)
      (NoAsan.ZL2.RtMSpec.ic_at is iin room a fl) s' ms').
  { intros a s' ms' HAT HAF POST.
    (* route (A)'s step at this grant *)
    assert (HAgr : IRealS.ii_w is = None -> snd (ubsan_halts.ZlibSpec.zmodel.HarnessFacts.inflate_p
      ubsan_halts.ZlibSpec.zmodel.InflateState.ivar_ref None (IRealS.ii_x is) (IRealS.izc is iin room) fl) <> None ->
                   exists pw jw, a = Some (pw, jw)).
    { intros EW NA. apply HAT. unfold i_wantsP. rewrite EW. cbn [option_map]. rewrite andb_true_r.
      rewrite (zi_wantsP_fl fl iin x room (proj1 RTI)).
      pose proof (ask_agree is x s_z iin room fl (pad_in x iin) (ubsan_halts.Z.ZIface.zlength iin) room HR2 HOK HC HZC
        (fun _ => 0)) as (AG & _).
      exact (proj1 AG NA). }
    assert (HAz : IRealS.ii_w is = None -> iaskL is iin room fl <> None -> a <> None).
    { intros EW NA. unfold iaskL in NA. rewrite HOK, EW in NA. cbn [negb] in NA.
      destruct (HAgr EW NA) as (pw & jw & ->). discriminate. }
    pose proof (istep is x s_z iin room fl (pad_in x iin) (ubsan_halts.Z.ZIface.zlength iin) room HR2 HOK HC HZC a HWz
      HAgr) as IST.
    pose proof (ZFACTS is iin room a fl x s_z HR2 (isr_headU is m S ISR) HOK HAz) as ZF.
    cbv zeta in IST.
    revert IST. destruct (zstepL is iin room a fl) as [[[[i1 used] outb] rc] msg] eqn:EZL.
    destruct (P.Zr_infl_fl.zi_inflate_fl fl (pad_in x iin) x (ubsan_halts.Z.ZIface.zlength iin) room true) as [[[[x1
      ai1] ao1] bs] rc1] eqn:EWF0.
    assert (EWF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_infl_fl.zi_inflate_fl fl
      (pad_in x iin) x (ubsan_halts.Z.ZIface.zlength iin) room true = (x1, ai1, ao1, bs, rc1)) by exact EWF0.
    intros IST.
        destruct IST as (ERC & EOB & EUS & EAO & ESS & ESW & (s_z1 & HR21)).
    destruct ZF as (ZRC & ZOB & ZUS & ZOL & ZTO & ZTI).
    assert (EIC : NoAsan.ZL2.RtMSpec.ic_at is iin room a fl = (rc, i1, used, outb)).
    { unfold NoAsan.ZL2.RtMSpec.ic_at. rewrite (zstep_eq is iin room a fl), EZL. reflexivity. }
    rewrite EIC.
    (* W5R's post at the same result *)
    assert (EOK : i_okP fl iin x room (option_map fst (IRealS.ii_w is)) (option_map (fun g0 => fst (fst g0)) a) = true).
    { unfold i_okP. destruct (i_wantsP fl iin x room (option_map fst (IRealS.ii_w is))) eqn:EWW; [| reflexivity].
      destruct (HAT eq_refl) as (g0 & wj0 & ->). reflexivity. }
    unfold inflate_postGR_P in POST. cbv zeta in POST.
    rewrite EOK, (zi_inflateP_fl fl iin x room true (proj1 RTI)), EWF in POST.
    destruct POST as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & q1 & q2 & ni' & POST).
    destruct POST as (EMS & PENV & EA0 & PUB' & ENI & ZR' & UARR').
    destruct PENV as ((errv2 & ENV2) & FRM2 & PRES & ESO & EFA).
    (* the stream's blocks after the call *)
    (* [C] W5N's block list after the call: the window's size i_wsz x1 is 2 ^ wbits of the spec state after it *)
    assert (EWS1 : i_wsz x1 = 2 ^ ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i1)).
    { pose proof HR21 as (IR21 & _ & ETR1 & _). unfold i_wsz, iwsz. rewrite <- ETR1. cbn [trIS
      ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits].
      unfold ubsan_halts.ZG.ZTaintI.IREL, ubsan_halts.ZG.RefInflateEqU.ICALL, ubsan_halts.ZG.RefInflateEqD.IEQ in IR21.
        cbv zeta in IR21.
      destruct IR21 as (((_ & _ & _ & _ & _ & _ & _ & _ & WB2 & _) & _) & _). f_equal. first [exact WB2 | symmetry; exact WB2]. }
    assert (EBLK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.iblk_list
      (i_windowP fl iin x room (option_map fst (IRealS.ii_w is)) (option_map (fun g0 => fst (fst g0)) a))
                     (match a with Some g0 => snd (fst g0) | None => iw_addr is end) (i_wsz x1) (fst (IRealS.ii_s is))
                       (NoAsan.ZL2.RtMSpec.gaddr (IRealS.ii_s is))
                   = iblks i1).
    { unfold iblks, iw_addr. rewrite ESW, ESS, EWS1. unfold i_windowP.
      pose proof ASK as ASK'. rewrite iask_eq in ASK'.
      destruct (IRealS.ii_w is) as [p|] eqn:EW.
      - assert (EWW : i_wantsP fl iin x room (option_map fst (Some p)) = false)
          by (unfold i_wantsP; cbn [option_map]; apply andb_false_r).
        rewrite EWW. rewrite (HAF EWW). reflexivity.
      - destruct (i_wantsP fl iin x room (option_map fst (@None NoAsan.ZL2.RtMSpec.gptr))) eqn:EWW.
        + destruct (HAT eq_refl) as (g0 & wj0 & ->). rewrite ASK'. reflexivity.
        + rewrite (HAF eq_refl). rewrite ASK'. reflexivity. }
    pose proof (isr_of_rep i1 x1 s_z1 m' S ltac:(rewrite <- EBLK; exact ZR') HR21) as ISR1.
    pose proof (isr_facts i1 m' S ISR1) as (_ & WLEN1).
    assert (EIN : ubsan_halts.Z.ZIface.zlength (ubsan_halts.Z.ZIface.zc_input (ubsan_halts.Z.ZApiInst.zi_zcall (pad_in x
      iin) x (ubsan_halts.Z.ZIface.zlength iin) room)) = rlen iin).
    { rewrite (zcallP_fl iin x room (proj1 RTI)). reflexivity. }
    rewrite EIN in EUS. subst outb.
    unfold gz_post.
    exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'.
    split; [exact EMS|]. split; [exact FRM2|].
    split.
    { cbn [fst snd]. apply (env_join c s' m' (O1 ++ (pq, kq) :: O2) i1 sp tp lo errv2 WLEN1); [rewrite <- EBLK; exact ENV2| exact LOSPe]. }
    split.
    { (* the frame: what is written outside the stream's 112 bytes is the room, an owned block apart from the caller's *)
      unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
      eapply lx_pres_sub; [exact PRES|]. intros av (NX & HCL). split.
      - cbn [rin_ivs fst snd] in NX |- *. unfold ZS_SIZEOF. intros [HS|[HQ|[]]]; [apply NX; left; exact HS|].
        destruct RROOM as (R0 & _ & R2 & R3 & R4). unfold NoAsan.ZL2.RtMSpec.gaddr in PQ1, PQ2.
        destruct HCL as [Hs|[(b & Hb & Hr)|(Hst & _)]].
        + num_lia.
        + assert (Hb' : In b (iblks is ++ map rblk (O1 ++ O2) ++ rc_lb c))
            by (apply in_or_app; right; apply in_or_app; right; exact Hb).
          pose proof (RAPART b Hb') as X. num_lia.
        + num_lia.
      - destruct HCL as [Hs|[(b & Hb & Hr)|Hst]];
          [left; exact Hs| right; left; exists b; split; [apply lb_caller; exact Hb| exact Hr]| right; right; exact Hst]. }
    split.
    { (* the input's bytes and the other owned blocks are kept *)
      unfold keeps. intros xw Hx.
      pose proof (bv_unsigned_in_range 64 xw) as RX. unfold bv_modulus in RX. cbn in RX.
      set (av := bv_unsigned xw) in *.
      assert (HQB : exists q, In q (O1 ++ O2) /\ NoAsan.ZL2.RtMSpec.gaddr (fst q) <= av < NoAsan.ZL2.RtMSpec.gaddr (fst
        q) + snd q).
      { cbn [outside fst snd] in Hx.
        destruct (Z_le_gt_dec P av) as [H1|H1]; [destruct (Z_lt_ge_dec av (P + rlen iin)) as [H2|H2]|].
        - destruct INO as [E0|((p & k & Hpk & A1 & A2) & _)].
          + subst iin. unfold rlen in H2. cbn [length Z.of_nat] in H2. lia.
          + exists (p, k). split; [exact Hpk|]. cbn [fst snd]. num_lia.
        - apply fp_in. intros Ho. apply Hx. split; [lia| exact Ho].
        - apply fp_in. intros Ho. apply Hx. split; [lia| exact Ho]. }
      destruct HQB as (q & Hq & Hr). destruct q as [[qb qa] qn].
      assert (HqL : In (rblk ((qb, qa), qn)) (iblks is ++ map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c))
        by (apply in_or_app; right; apply lb_other; exact Hq).
      pose proof (RHEAP_block_range_proof _ _ _ _ HP HqL) as (_ & _ & _ & QC & _).
      assert (HqA : In (rblk ((qb, qa), qn)) (iblks is ++ map rblk (O1 ++ O2) ++ rc_lb c))
        by (apply in_or_app; right; apply in_or_app; left; apply in_map; exact Hq).
      pose proof (RAPART (rblk ((qb, qa), qn)) HqA) as X.
      destruct pq as [pqb pqa].
      unfold rblk, NoAsan.ZL2.RtMSpec.gaddr in QC, X, Hr, PQ1, PQ2. cbn [blk_addr blk_size fst snd] in QC, X, Hr, PQ1,
        PQ2.
      rewrite <- (wa_unsigned_id xw). apply (PRES av); [lia|].
      split.
      - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. intros [HS|[HQ|[]]]; num_lia.
      - right. left. exists (rblk ((qb, qa), qn)). split; [apply lb_other; exact Hq| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
    (* the answer *)
    cbv beta iota zeta.
    split; [rewrite ERC; exact EA0|].
    split; [exact ZRC|].
    split; [exact ISR1|].
    split.
    { intros N1 N2 N3. unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_itin]. exact (ZTI N1 N2 N3). }
    split.
    { intros N1 N2 N3. unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_itout]. exact (ZTO N1 N2 N3). }
    split.
    { exists q1, q2.
      pose proof HR21 as (_ & _ & _ & EZS1 & _).
      assert (E1 : zc_itin z i1 = i_total_in the_zapi x1).
      { unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_itin]. unfold IRealS.i_tin. rewrite <- EZS1. unfold the_zapi.
        cbn [i_total_in ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_in]. reflexivity.
          }
      assert (E2 : zc_itout z i1 = i_total_out the_zapi x1).
      { unfold NoAsan.ZL2.RtMSpec.rzc_spec. cbn [zc_itout]. unfold IRealS.i_tout. rewrite <- EZS1. unfold the_zapi.
        cbn [i_total_out ubsan_halts.Z.ZApiInst.zinst trZS ubsan_halts.ZlibSpec.zmodel.ZIface.zs_total_out].
          reflexivity. }
      rewrite E1, E2.
      replace (P + used) with ni' by (unfold ubsan_halts.Z.ZIface.zlength, rlen in *; num_lia).
      replace (rlen iin - used) with ai1 by (unfold rlen in *; num_lia).
      replace (room - rlen bs) with ao1 by (unfold ubsan_halts.Z.ZIface.zlength, rlen in *; num_lia).
      exact PUB'. }
    split.
    { assert (LO : (length bs <= length old)%nat) by (unfold rlen in ZOL; num_lia).
      rewrite (zstore0_appU bs old LO) in UARR'. unfold to_bytes in UARR'. rewrite map_app in UARR'.
      destruct UARR' as (UB & _). apply (proj1 (bytes_at_app _ m' Q _ _)) in UB. destruct UB as (OB & _). exact OB. }
    split; [exact ZOB|]. split; [exact ZUS|]. split; [exact ZOL|].
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.zr_i_def_stream m' S _ x1 ZR') as (j64 & J64).
    assert (ALL : rw_cells usegs m' S (zs_pub ni' ai1 (i_total_in the_zapi x1) (Q + ubsan_halts.Z.ZIface.zlength bs) ao1
      (i_total_out the_zapi x1) q1 q2
                                        ++ [CB 64 j64])).
    { apply (proj2 (Malloc_ifaceP.rw_cells_app usegs m' S _ _)). split; [exact PUB'| exact J64]. }
    split.
    { destruct (rw_cells_forget usegs m' _ _ ALL) as (j & Hj). exists j. exact Hj. }
    (* (R') form (C): the room's whole block stays writable: inside the room by W5R's u8arr (UARR'), elsewhere in
       the block by W5R's frame (lx_pres outside the stream's 112 bytes and the room) *)
    destruct WPQ as (WP0 & WP1 & WP2).
    assert (LOB : (length bs <= length old)%nat) by (unfold rlen in ZOL; num_lia).
    pose proof UARR' as (_ & WQ).
    rewrite (zstore0_appU bs old LOB) in WQ. unfold to_bytes in WQ.
    rewrite length_map, length_app, length_skipn in WQ.
    destruct WQ as (_ & _ & WQ).
    pose proof RROOM as (RR0 & _ & RR2 & RR3 & RR4).
    pose proof SIF as (SF1 & SF2 & _).
    unfold NoAsan.ZL2.RtMSpec.gaddr in PQ1, PQ2, WP0, WP1, WP2 |- *.
    split; [exact WP0|]. split; [exact WP1|]. intros i Hi.
    assert (KEEP : ~ (Q <= snd pq + i < Q + room) -> wview usegs m' (wa (snd pq + i)) <> None).
    { intros NR.
      assert (KC : lx_client (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c) (bv_unsigned sp)
                     [(S, S + ZS_SIZEOF); (Q, Q + room)] (snd pq + i)).
      { split.
        - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. intros [HS|[HQ|[]]]; [num_lia| exact (NR HQ)].
        - right. left. exists (rblk (pq, kq)).
          split; [apply lb_room| unfold rblk, NoAsan.ZL2.RtMSpec.gaddr; cbn [blk_addr blk_size fst snd]; lia]. }
      destruct (PRES (snd pq + i) ltac:(num_lia) KC) as (_ & KW). apply KW, WP2, Hi. }
    destruct (Z_le_gt_dec Q (snd pq + i)) as [H1|H1]; [destruct (Z_lt_ge_dec (snd pq + i) (Q + room)) as [H2|H2]|].
    - replace (snd pq + i) with (Q + (snd pq + i - Q)) by lia. apply WQ. num_lia.
    - apply KEEP. lia.
    - apply KEEP. lia. }
  revert W5 ASK. destruct (i_wantsP fl iin x room (option_map fst (IRealS.ii_w is))) eqn:EWANT; intros W5 ASK.
  - (* the call asks: W5R's grant, then the model's answer *)
    rewrite (icall_prog_askN cu u2win is iin room fl (i_wszP fl iin x room) ASK).   (* [C] W5N's grant at the window's size *)
    eapply implM_bind; [exact W5|].
    intros r s' ms' POST. destruct r as [[g wj]|]; [| apply implM_unr].
    apply implM_ret. apply evt_done.
    apply (POSTOK (Some (g, wj)) s' ms'); [intros _; exists g, wj; reflexivity| intros E; discriminate E| exact POST].
  - rewrite (icall_prog_noask cu u2win is iin room fl ASK).
    eapply implM_bind; [exact W5|].
    intros r s' ms' POST. destruct r as [g|]; [apply implM_unr|].
    apply implM_ret. apply evt_done.
    apply (POSTOK None s' ms'); [intros E; discriminate E| intros _; reflexivity| exact POST].
Qed.

End Br2.
