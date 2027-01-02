(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the output buffer and length proof. *)
(** * W5U.U.RtCalleeBr2U - the U twin (UBSan round-trip image RtImageU) of plain live                    (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)
(* zlib 1.4 (                  , DEV draft r0,           s5): diff3 of the U 1.3.1 text (mine) with plain 1.3.1 -> plain
   1.4 (both through        's porter,                        ;                              ); the one conflict (the
   1.3.1 destLen = 0 hypotheses U2STMT0 / U2REF0) takes plain 1.4's side (deleted); the U route-(E) premise SRC0 of
   RtM2UDefs' contract stays threaded through spec_x0 and br5 but is no longer used at n = 0 (runcompress2_stmtW has no
   `In src SRCS` premise). *)

(* unit-d            c2fam at 1.4 (                     from RtCalleeBr2.v md5                                 ): uncompress2 at its 1.4 wrapper; n = 0 through the same statement at dlen 0 (no buf at 1.4) *)
(* unit-d            (RtM2Defs r5 + RtEnvLX r3,                   ). *)
(* unit-d            ((a) destLen = 0, row 6) by                  REPLACE of RtCalleeBr2.v md5                                 ; adds u2_extra0 / rt_uncompress2_spec_x0 / u2_refines0 / rt_uncompress2_br0 (every n); every existing line kept. *)
(* unit-d            ((a) re-base onto live's RtEnvLX r2: rt_env also says lo <= sp) by                      from br1's md5                                   *)
(** * ZL2W.RtCalleeBr2 — unit-d           , M2-callees (d2) for uncompress2: RtCalleeBr's uncompress2 bridge with the
      model-side obligation [u2_refines2] stated over RtU2ArmU.u2_rel2 (the code always; bytes, their count and the
      written-back source length only on Z_OK), which is what RtM2Defs r1's post reads. RtCalleeBrU.u2_refines asked
      the whole result to agree, which rzc_spec's arm does not give on a refused allocation (it answers (-4, [], 0)
      where W5P's run keeps the bytes made so far and *sourceLen), and the post does not need. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Codec.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem
  ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZApiC
  ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzRel Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zc_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_wkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zc_ifaceR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.Z.ZApiOkCR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtCalleeBrU Core.ZL2W.RtMsim Ubsan.ZL2W.RtU2ArmU.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Transparent the_zapi the_zapiC.

Section Br2.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Variable z : rt_zc (Monad.M PState) rgptr.
Variable cstk : rt_callee -> Z.

(** rzc_spec's uncompress2 arm refines W5P's uncompress2Mr in u2_rel2 (the model-side obligation) *)
Definition u2_refines2 : Prop :=
  forall (cb : list Z) (n : Z) (s : PState) (ms : machine_state)
         (Q : Z * list Z * Z * Z -> PState -> machine_state -> Prop),
    0 <= n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun x => 0 <= x < 256) cb ->
    implM usegs (uncompress2Mr n cb (rlen cb)) s Q ms ->
    implM usegs (zc_uncompress2 z cb n) s (fun r1 s' ms' => exists r2, Q r2 s' ms' /\ u2_rel2 r1 r2) ms.

Definition u2_msim2 : Prop :=
  forall (cb : list Z) (n : Z),
    0 <= n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun x => 0 <= x < 256) cb ->
    msim u2_rel2 (zc_uncompress2 z cb n) (uncompress2Mr n cb (rlen cb)).

Lemma u2_refines2_of_msim : u2_msim2 -> u2_refines2.
Proof.
  intros H cb n s ms Q DL CL CF H2.
  eapply implM_msim; [exact (H cb n DL CL CF)| exact H2|].
  cbv beta. intros a b s' ms' R HQ. exists b. split; [exact HQ| exact R].
Qed.

Hypothesis HND : RHEAP_blocks_nodup_stmt.
Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
Hypothesis HBR : RHEAP_block_range_stmt.
Hypothesis U2STMT : runcompress2_stmtW.
Hypothesis U2REF : u2_refines2.
Hypothesis CSTKU : cstk RCUncompress2 = ZC_U2W_STACK.

Theorem rt_uncompress2_br2 : rt_uncompress2_spec_x z cstk.
Proof.
  unfold rt_uncompress2_spec_x, call_contract. intros O1 O2 O3 q p k bound n L1 L2 cb.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as ((-> & -> & -> & -> & PLC & PSC & PLLO & PSLO & SRC & SRCF & CBL & NR & EK)
                   & (N0 & PLHI & PL8 & PSHI & PS8 & PLPS & BNDB & (uc & UCL & UARR) & (cbt & CBTL & CBTF & CARR & CBT))).
  assert (EK' : k = n) by (rewrite EK; destruct (Z.eqb_spec n 0); lia). clear EK. subst k.
  destruct (br_env_lx _ _ _ _ _ _ _ ENV) as (errv & ENV').
  pose proof (proj2 ENV) as HLOsp.
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & SPB & B63 & ST & LOC & LOG & _ & _ & _). cbn [app] in HP.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (LOSP' : lo <= bv_unsigned sp) by (rewrite CSTKU in LOSP; unfold ZC_U2W_STACK, ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK in LOSP; lia).
  change (2 ^ 28) with 268435456 in NR.
  set (O := O1 ++ (q, n) :: O2 ++ (p, bound) :: O3) in *.
  assert (INQ : In (fst q, snd q, n) (br_lb c O)) by (exact (br_in_owned c O1 (O2 ++ (p, bound) :: O3) q n)).
  assert (INP : In (fst p, snd p, bound) (br_lb c O)).
  { unfold O, br_lb. apply in_or_app. left. rewrite map_app. apply in_or_app. right. right. rewrite map_app.
    apply in_or_app. right. left. reflexivity. }
  pose proof (HBR _ _ _ _ HP INQ) as (U0 & U16 & _ & UC & UI). cbn [blk_addr blk_size fst snd] in U0, UC, UI.
  assert (ECB : ztake (rlen cb) cbt = cb).
  { unfold ztake, rlen. rewrite Nat2Z.id. exact CBT. }
  assert (CBL' : rlen cb <= 1073741824) by (unfold rlen; lia).
  eapply implM_mono.
  { eapply (U2REF cb n s _ _ ltac:(lia) CBL' SRCF).
    eapply (U2STMT ra sp gp tp t0 t1 t2 s0 s1 _ _ _ _ a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
              s (br_lb c O) (fst q) (fst p) (snd q) n n L1 (snd p) bound (rlen cb) L2 uc cbt cb lo (rc_b c) errv (rc_canary c));
      [ exact ENV' | exact INQ | lia | exact UARR | exact UCL
      | exact PLC | exact PLLO | exact PLHI | exact PL8
      | exact INP | exact CARR | exact CBTL | exact CBTF
      | unfold rlen in *; lia | exact ECB
      | exact PSC | exact PSLO | exact PSHI | exact PS8 | exact PLPS
      | exact (br_ids_ne HND _ _ _ _ _ _ _ _ _ _ HP)
      | lia | exact BNDB
      | rewrite <- CSTKU; exact LOSP | exact SP16 | exact FRM
      | reflexivity | reflexivity | reflexivity | reflexivity ]. }
  cbv beta. intros r1 s' ms' (r2 & PO & EC & OK). destruct r2 as [[[rc out] tout] sl']. destruct r1 as [[uret outb] slen].
  cbn [fst snd] in EC, OK. subst uret.
  unfold runcompress2_postR in PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> &
                  ((errv' & ENV2) & FRM2 & PRES & ESO & EFA) & HA0 & Decoded).
  apply Codec.expand_size in Decoded.
  destruct Decoded as (OUTA & [_ LOUT] & TO64 & PLC2 & PSC2 & _).
  change (zlength out <= n) in LOUT.
  change (u8arr usegs m' (raddr q) (to_bytes (ZHarness.zstore uc 0 out))) in OUTA.
  unfold gz_post. do 15 eexists. exists F', fc', m'. split; [reflexivity|].
  split; [exact FRM2|].
  split; [exact (br_lx_env _ _ _ _ _ _ _ _ ENV2 HLOsp)|].
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros a (NX & HC). split.
    - cbn [rin_ivs fst snd] in NX |- *. intros [Hd|[Hl|[Hs|[]]]]; [| apply NX; left; exact Hl| apply NX; right; left; exact Hs].
      destruct HC as [Hs|[(b & Hb & Hr)|(Hst & _)]].
      + lia.
      + assert (Hb' : In b (map rblk (O1 ++ O2 ++ (p, bound) :: O3) ++ rc_lb c)) by (apply in_or_app; right; exact Hb).
        pose proof (br_dest_apart HND HBD _ _ _ _ _ _ _ _ HP Hb') as X. lia.
      + lia.
    - destruct HC as [Hs|[(b & Hb & Hr)|Hst]]; [left; exact Hs| right; left| right; right; exact Hst].
      exists b. split; [unfold br_lb; apply in_or_app; right; exact Hb| exact Hr]. }
  split.
  { unfold keeps. intros x Hx.
    destruct (br_fp_in _ _ Hx) as (q' & Hq & Hr).
    assert (Hb : In (rblk q') (map rblk (O1 ++ O2 ++ (p, bound) :: O3) ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    pose proof (br_dest_apart HND HBD _ _ _ _ _ _ _ _ HP Hb) as X. unfold rblk, raddr in X, Hr. cbn [blk_addr blk_size fst snd] in X.
    pose proof (br_in_other c O1 (O2 ++ (p, bound) :: O3) q n q' Hq) as HbL.
    pose proof (HBR _ _ _ _ HP HbL) as (Q0 & _ & _ & QC & _). unfold rblk in QC. cbn [blk_addr blk_size fst snd] in QC.
    pose proof (bv_unsigned_in_range 64 x) as RX. unfold bv_modulus in RX. cbn in RX.
    rewrite <- (wa_unsigned_id x).
    apply (PRES (bv_unsigned x)); [lia|].
    split.
    - cbn [rin_ivs fst snd]. intros [Hd|[Hl|[Hs|[]]]]; lia.
    - right. left. exists (rblk q'). split; [exact HbL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta iota.
  split; [rewrite HA0; unfold wint, MallocRep.wz; apply Z_to_bv_mod64|].
  intros RC0. destruct (OK RC0) as (ER & EL & OF). injection ER as -> ->.
  assert (LO : (length out <= length uc)%nat) by (unfold rlen, zlength in *; lia).
  rewrite zstore0_app in OUTA by exact LO. unfold to_bytes in OUTA. rewrite map_app in OUTA.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u8arr_app in OUTA. destruct OUTA as [(OB & _) _].
  split; [exact OB|]. split; [exact OF|]. split; [unfold zlength in LOUT; lia|].
  split; [unfold rlen in EL; rewrite EL; exact PLC2| exact PSC2].
Qed.

(** ** destLen = 0 ((a), unit-d           ): RtCalleeBr's u2_extra without [0 < n] (                          md5                                 ), its contract at every n, and the bridge: rt_uncompress2_br2 at n > 0; at n = 0 W5P's walk at *destLen = 0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zc_iface.runcompress2_stmt0) and the arm at room 0 (u2_refines0, from RtU2ArmU.u2_arm_msim0) *)
Local Notation call := (call_contract usegs rt_env rt_frame).

Definition u2_extra0 (c : rt_cl) (m : mem) (q p : rgptr) (n bound L1 L2 : Z) (cb : list Z) : Prop :=
  L1 + 8 <= rc_b c /\ L1 mod 8 = 0 /\ L2 + 8 <= rc_b c /\ L2 mod 8 = 0 /\ (L1 + 8 <= L2 \/ L2 + 8 <= L1)
  /\ bound <= 1073741824
  /\ (exists uc : list Z, rlen uc = n /\ u8arr usegs m (raddr q) (zbytes uc))
  /\ (exists cbt : list Z, rlen cbt = bound /\ Forall (fun x => 0 <= x < 256) cbt /\ u8arr usegs m (raddr p) (zbytes cbt)
                           /\ firstn (length cb) cbt = cb).

Definition rt_uncompress2_spec_x0 : Prop :=
  forall (O1 O2 O3 : list (rgptr * Z)) (q p : rgptr) (k bound n L1 L2 : Z) (cb : list Z),
  call (rt_callee_pc RCUncompress2) (cstk RCUncompress2) (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (zc_uncompress2 z cb n) [(L1, L1 + 8); (L2, L2 + 8)] (fp_of raddr (O1 ++ O2 ++ (p, bound) :: O3))
    (fun _ => O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)
    (fun c s m sp a0 a1 a2 a3 _ _ _ _ =>
       (a0 = wz (raddr q) /\ a1 = wz L1 /\ a2 = wz (raddr p) /\ a3 = wz L2
       /\ rw_cells usegs m L1 [C8 (wz n)] /\ rw_cells usegs m L2 [C8 (wz (Z.of_nat (length cb)))]
       /\ bv_unsigned sp <= L1 /\ bv_unsigned sp <= L2
       /\ bytes_at usegs m (raddr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
       /\ Z.of_nat (length cb) <= bound /\ 0 <= n <= 2 ^ 28 /\ k = (if n =? 0 then 1 else n))
       /\ u2_extra0 c m q p n bound L1 L2 cb /\ (n = 0 -> In cb rt_empty_streams))
    (fun r _ m' a0' =>
       let '(uret, outb, slen) := r in
       a0' = wz uret
       /\ (uret = 0 ->
           bytes_at usegs m' (raddr q) (zbytes outb) /\ Forall (fun x => 0 <= x < 256) outb
           /\ Z.of_nat (length outb) <= n
           /\ rw_cells usegs m' L1 [C8 (wz (Z.of_nat (length outb)))] /\ rw_cells usegs m' L2 [C8 (wz slen)])).

(** the call contract's pre at n > 0 is RtCalleeBr's: u2_extra is [0 < n] and u2_extra0 *)
Lemma u2_extra_of0 : forall c m q p n bound L1 L2 cb, 0 < n -> u2_extra0 c m q p n bound L1 L2 cb ->
  u2_extra c m q p n bound L1 L2 cb.
Proof. intros c m q p n bound L1 L2 cb N X. split; [exact N| exact X]. Qed.


Theorem rt_uncompress2_br0 : rt_uncompress2_spec_x0.
Proof.
  unfold rt_uncompress2_spec_x0, call_contract. intros O1 O2 O3 q p k bound n L1 L2 cb.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct (Z.eq_dec n 0) as [N0|N0].
  2:{ (* n > 0: the bridge of record *)
      pose proof rt_uncompress2_br2 as BR. unfold rt_uncompress2_spec_x, call_contract in BR.
      refine (BR O1 O2 O3 q p k bound n L1 L2 cb ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m c s lo ENV _ LOSP SP16 FRM).
      destruct PRE as [PA [PX _]]. split; [exact PA|].
      pose proof PA as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NR & _).
      apply u2_extra_of0; [lia| exact PX]. }
  (* n = 0: *destLen = 0. c2fam at 1.4: zlib 1.4 has no destLen = 0 buffer; uncompress2 runs its ordinary loop at
     dlen 0 with dest = q's 1-byte block (avail_out 0), so runcompress2_stmtW at dlen 0, kU = 1 *)
  subst n.
  destruct PRE as ((-> & -> & -> & -> & PLC & PSC & PLLO & PSLO & SRC & SRCF & CBL & NR & EK)
                   & (PLHI & PL8 & PSHI & PS8 & PLPS & BNDB & (uc & UCL & UARR) & (cbt & CBTL & CBTF & CARR & CBT)) & SRC0).
  cbn in EK. subst k.
  destruct (br_env_lx _ _ _ _ _ _ _ ENV) as (errv & ENV').
  pose proof (proj2 ENV) as HLOsp.
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & SPB & B63 & ST & LOC & LOG & _ & _ & _). cbn [app] in HP.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (LOSP' : lo <= bv_unsigned sp) by (rewrite CSTKU in LOSP; unfold ZC_U2W_STACK, ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK in LOSP; lia).
  set (O := O1 ++ (q, 1) :: O2 ++ (p, bound) :: O3) in *.
  assert (INQ : In (fst q, snd q, 1) (br_lb c O)) by (exact (br_in_owned c O1 (O2 ++ (p, bound) :: O3) q 1)).
  assert (INP : In (fst p, snd p, bound) (br_lb c O)).
  { unfold O, br_lb. apply in_or_app. left. rewrite map_app. apply in_or_app. right. right. rewrite map_app.
    apply in_or_app. right. left. reflexivity. }
  pose proof (HBR _ _ _ _ HP INQ) as (U0 & U16 & _ & UC & UI). cbn [blk_addr blk_size fst snd] in U0, UC, UI.
  assert (ECB : ztake (rlen cb) cbt = cb).
  { unfold ztake, rlen. rewrite Nat2Z.id. exact CBT. }
  assert (CBL' : rlen cb <= 1073741824) by (unfold rlen; lia).
  eapply implM_mono.
  { eapply (U2REF cb 0 s _ _ ltac:(lia) CBL' SRCF).
    eapply (U2STMT ra sp gp tp t0 t1 t2 s0 s1 _ _ _ _ a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
              s (br_lb c O) (fst q) (fst p) (snd q) 1 0 L1 (snd p) bound (rlen cb) L2 uc cbt cb lo (rc_b c) errv (rc_canary c));
      [ exact ENV' | exact INQ | lia | exact UARR | exact UCL
      | exact PLC | exact PLLO | exact PLHI | exact PL8
      | exact INP | exact CARR | exact CBTL | exact CBTF
      | unfold rlen in *; lia | exact ECB
      | exact PSC | exact PSLO | exact PSHI | exact PS8 | exact PLPS
      | exact (br_ids_ne HND _ _ _ _ _ _ _ _ _ _ HP)
      | lia | exact BNDB
      | rewrite <- CSTKU; exact LOSP | exact SP16 | exact FRM
      | reflexivity | reflexivity | reflexivity | reflexivity ]. }
  cbv beta. intros r1 s' ms' (r2 & PO & EC & OK). destruct r2 as [[[rc out] tout] sl']. destruct r1 as [[uret outb] slen].
  cbn [fst snd] in EC, OK. subst uret.
  unfold runcompress2_postR in PO. cbv beta iota in PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> &
                  ((errv' & ENV2) & FRM2 & PRES & ESO & EFA) & HA0 & Decoded).
  apply Codec.expand_size in Decoded.
  destruct Decoded as (OUTA & [_ LOUT] & TO64 & PLC2 & PSC2 & _).
  change (zlength out <= 0) in LOUT.
  unfold gz_post. do 15 eexists. exists F', fc', m'. split; [reflexivity|].
  split; [exact FRM2|].
  split; [exact (br_lx_env _ _ _ _ _ _ _ _ ENV2 HLOsp)|].
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros a (NX & HC). split.
    - cbn [rin_ivs fst snd] in NX |- *. intros [Hd|[Hl|[Hs|[]]]]; [lia| apply NX; left; exact Hl| apply NX; right; left; exact Hs].
    - destruct HC as [Hs|[(b & Hb & Hr)|Hst]]; [left; exact Hs| right; left| right; right; exact Hst].
      exists b. split; [unfold br_lb; apply in_or_app; right; exact Hb| exact Hr]. }
  split.
  { unfold keeps. intros x Hx.
    destruct (br_fp_in _ _ Hx) as (q' & Hq & Hr).
    pose proof (br_in_other c O1 (O2 ++ (p, bound) :: O3) q 1 q' Hq) as HbL.
    pose proof (HBR _ _ _ _ HP HbL) as (Q0 & _ & _ & QC & _). unfold rblk in QC. cbn [blk_addr blk_size fst snd] in QC.
    unfold raddr in Hr.
    pose proof (bv_unsigned_in_range 64 x) as RX. unfold bv_modulus in RX. cbn in RX.
    rewrite <- (wa_unsigned_id x).
    apply (PRES (bv_unsigned x)); [lia|].
    split.
    - cbn [rin_ivs fst snd]. intros [Hd|[Hl|[Hs|[]]]]; lia.
    - right. left. exists (rblk q'). split; [exact HbL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta iota.
  split; [rewrite HA0; unfold wint, MallocRep.wz; apply Z_to_bv_mod64|].
  intros RC0. destruct (OK RC0) as (ER & EL & OF). injection ER as -> ->.
  assert (EO : out = []) by (destruct out as [|o os]; [reflexivity| unfold zlength in LOUT; cbn [length] in LOUT; lia]).
  subst out.
  split.
  { unfold raddr. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia. }
  split; [constructor|]. split; [cbn; lia|].
  split; [unfold rlen in EL; rewrite EL; exact PLC2| exact PSC2].
Qed.
(** ** RtM2Defs r5 (                 ,         ): live's uncompress2 contract; its pre now carries the four facts
    u2_extra0 asks (the length cells apart, bound <= 2^30, both blocks writable with bytes), and the length cells'
    clients put them in the caller's stack (a caller block lies below lo <= sp <= L) *)
Lemma unsigned_zbytes : forall cb : list Z, Forall (fun x => 0 <= x < 256) cb ->
  map (fun b => bv_unsigned b) (zbytes cb) = cb.
Proof.
  induction cb as [|x cb IH]; intros F; [reflexivity|].
  apply Forall_cons_iff in F. destruct F as (Fx & Fr).
  unfold zbytes. cbn [map]. f_equal; [| exact (IH Fr)].
  rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus. cbn. lia.
Qed.

Theorem rt_uncompress2_br5 : rt_uncompress2_spec z raddr rt_env rt_frame rt_client cstk.
Proof using CE__ RN__ z cstk HND HBD HBR U2STMT U2REF CSTKU.
  unfold rt_uncompress2_spec. intros O1 O2 O3 q p k bound n L1 L2 cb.
  pose proof (rt_uncompress2_br0 O1 O2 O3 q p k bound n L1 L2 cb) as BR.
  unfold call_contract in BR |- *.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  refine (BR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
             ENV _ LOSP SP16 FRM).
  destruct PRE as (EA0 & EA1 & EA2 & EA3 & PLC & PSC & PLLO & PSLO & PL8 & PS8 & CL1 & CL2 & SRC & SRCF & CBL & NR & EK
                   & LAP & BNDB & (WQ & (bsq & BQL & BQB)) & (WP & (bsp & BPL & BPB)) & SRC0).
  destruct (br_env_lx _ _ _ _ _ _ _ ENV) as (errv & ENV').
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & SPB & B63 & ST & LOC & LOG & _ & _ & _). cbn [app] in HP.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (LOSP' : lo <= bv_unsigned sp)
    by (rewrite CSTKU in LOSP; unfold ZC_U2W_STACK, ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK in LOSP; lia).
  (* a length cell's client is the caller's stack *)
  assert (CLHI : forall A, bv_unsigned sp <= A -> rt_client c s sp A 8 -> A + 8 <= rc_b c).
  { intros A HA HC. destruct HC as [(_ & H)|[(b & Hb & B1 & B2)|(N8 & _)]]; [exact H| |lia].
    assert (Hb' : In b (br_lb c (O1 ++ (q, k) :: O2 ++ (p, bound) :: O3)))
      by (unfold br_lb; apply in_or_app; right; exact Hb).
    destruct (HBR _ _ _ _ HP Hb') as (_ & _ & _ & BC & _). lia. }
  split.
  { split; [exact EA0|]. split; [exact EA1|]. split; [exact EA2|]. split; [exact EA3|].
    split; [exact PLC|]. split; [exact PSC|]. split; [exact PLLO|]. split; [exact PSLO|].
    split; [exact SRC|]. split; [exact SRCF|]. split; [exact CBL|]. split; [exact NR| exact EK]. }
  split; [| exact SRC0].
  split; [exact (CLHI L1 PLLO CL1)|]. split; [exact PL8|].
  split; [exact (CLHI L2 PSLO CL2)|]. split; [exact PS8|].
  split; [exact LAP|].
  split; [change (2 ^ 30) with 1073741824 in BNDB; exact BNDB|].
  split.
  { (* the destination: n bytes of q's block (k = n, or k = 1 and n = 0) *)
    assert (QFULL : u8arr usegs m (raddr q) (zbytes (map (fun b => bv_unsigned b) bsq))).
    { rewrite zbytes_unsigned. split; [exact BQB| rewrite BQL; exact WQ]. }
    destruct (Z.eq_dec n 0) as [N0|N0].
    - exists []. split; [subst n; reflexivity|].
      rewrite <- (app_nil_l (zbytes (map (fun b => bv_unsigned b) bsq))) in QFULL.
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u8arr_app in QFULL. exact (proj1 QFULL).
    - exists (map (fun b => bv_unsigned b) bsq). split; [| exact QFULL].
      apply Z.eqb_neq in N0. rewrite N0 in EK. subst k.
      unfold rlen, zlength. rewrite length_map. exact BQL. }
  (* the source block: cb, then the block's own bytes past it *)
  assert (LCB : (length cb <= length bsp)%nat) by lia.
  set (cbt := map (fun b => bv_unsigned b) (zbytes cb ++ skipn (length cb) bsp)).
  assert (ZCBT : zbytes cbt = zbytes cb ++ skipn (length cb) bsp) by (unfold cbt; apply zbytes_unsigned).
  assert (LZCB : length (zbytes cb) = length cb) by (unfold zbytes; apply length_map).
  exists cbt.
  split.
  { unfold cbt, rlen, zlength. rewrite length_map, length_app, length_skipn, LZCB. lia. }
  split.
  { unfold cbt. apply Forall_map. apply Forall_forall. intros b _.
    pose proof (bv_unsigned_in_range 8 b) as RB. unfold bv_modulus in RB. cbn in RB. lia. }
  split.
  { rewrite ZCBT. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u8arr_app. split.
    - split; [exact SRC|]. rewrite LZCB.
      destruct WP as (W0 & W1 & W2). split; [lia|]. split; [lia|]. intros i Hi. apply W2. lia.
    - rewrite <- (firstn_skipn (length cb) bsp) in BPB.
      apply bytes_at_app in BPB. destruct BPB as (_ & BSK).
      rewrite length_firstn, Nat.min_l in BSK by exact LCB. rewrite LZCB.
      split; [exact BSK|].
      destruct WP as (W0 & W1 & W2). rewrite length_skipn.
      split; [lia|]. split; [lia|]. intros i Hi.
      replace (raddr p + Z.of_nat (length cb) + i) with (raddr p + (Z.of_nat (length cb) + i)) by lia.
      apply W2. lia. }
  unfold cbt. rewrite map_app, (unsigned_zbytes cb SRCF).
  rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r. apply firstn_all.
Qed.

End Br2.
