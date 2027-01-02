(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-12. Share the output buffer and length proof. *)
(** * W5U.U.RtCalleeBrU - the U twin (UBSan round-trip image RtImageU) of plain live                   (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            c2fam at 1.4 (                    from RtCalleeBr.v md5                                 ): uncompress2 at its 1.4 wrapper (runcompress2_stmtW, ZC_U2W_STACK; the destination block (q, n) with dlen <= kU) *)
(* unit-d            (RtM2Defs r5 + RtEnvLX r3,                   ). *)
(* unit-d            (           the compress2 family into live): the empty source; live's compress2 contract (                ). *)
(* unit-d            ((a) re-base onto live's RtEnvLX r2: rt_env also says lo <= sp) by                      from br1's md5                                   *)
(** * ZL2W.RtCalleeBr — unit-d           , M2-callees (d): W5P's compress2 contract (lx_env form, rcompress2_stmtR)
      as RtM2Defs' rt_compress2_spec at RtEnvLX r1 (call_contract over rt_env / rt_frame / rt_client).

    - The model side is a NAMED hypothesis [c2_refines]: rzc_spec's compress2 arm refines W5P's compress2Mr result
      for result (code, bytes). It is discharged at the instance by the program relation (picks erased, bind laws)
      and               's equality rt_compress2 = c2_pure's (code, bytes); nothing here assumes its truth.
    - [zb_eq]: M1's compressBound is W5P's on 0..2^28.
    - [c2_extra]: four facts RtM2Defs r1's pre does not give and W5P's walk reads (asked of            for r2,
      note unit-d        s3): the length cell L below the stack top and 8-aligned, the destination block's bytes,
      and the source inside a caller block. [rt_compress2_spec_x] is r1's statement with them added to the pre. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.U.Zc_empty.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Z_cboundR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.Z.ZApiOkCR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU Ubsan.ZL2W.RtM2UDefs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Transparent the_zapi the_zapiC.

Section Br.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Variable z : rt_zc (Monad.M PState) rgptr.
Variable cstk : rt_callee -> Z.

(** M1's compressBound is W5P's on the harness's sizes *)
Definition zb_eq : Prop := forall n, 0 <= n <= 268435456 -> zc_bound z n = ZApiC.zc_bound the_zapiC n.

(** rzc_spec's compress2 arm refines W5P's compress2Mr, result for result (the model-side obligation) *)
Definition c2_refines : Prop :=
  forall (data : list Z) (bound level : Z) (s : PState) (ms : machine_state)
         (Q : Z * list Z * Z -> PState -> machine_state -> Prop),
    -1 <= level <= 9 -> 0 <= rlen data <= 268435456 -> bound = ZApiC.zc_bound the_zapiC (rlen data) ->
    Forall (fun x => 0 <= x < 256) data ->
    implM usegs (compress2Mr bound data level) s Q ms ->
    implM usegs (zc_compress2 z data bound level) s
          (fun r1 s' ms' => exists r2, Q r2 s' ms' /\ r1 = (fst (fst r2), snd (fst r2))) ms.

(** what W5P's walk reads that RtM2Defs r1's pre leaves out *)
Definition c2_extra (c : rt_cl) (m : mem) (p : rgptr) (bound L Src n : Z) : Prop :=
  L + 8 <= rc_b c /\ L mod 8 = 0
  /\ (exists oldc : list Z, rlen oldc = bound /\ u8arr usegs m (raddr p) (zbytes oldc))
  /\ (exists b, In b (rc_lb c) /\ blk_addr b <= Src /\ Src + n <= blk_addr b + blk_size b).

Local Notation call := (call_contract usegs rt_env rt_frame).

Definition rt_compress2_spec_x : Prop :=
  forall (O1 O2 : list (rgptr * Z)) (p : rgptr) (bound L Src level : Z) (data : list Z),
  call (rt_callee_pc RCCompress2) (cstk RCCompress2) (O1 ++ (p, bound) :: O2)
    (zc_compress2 z data bound level) [(L, L + 8)] (fp_of raddr (O1 ++ O2))
    (fun _ => O1 ++ (p, bound) :: O2)
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       (a0 = wz (raddr p) /\ a1 = wz L /\ a2 = wz Src /\ a3 = wz (Z.of_nat (length data)) /\ a4 = wz level
       /\ rw_cells usegs m L [C8 (wz bound)] /\ bv_unsigned sp <= L
       /\ bytes_at usegs m Src (zbytes data) /\ Forall (fun x => 0 <= x < 256) data
       /\ rt_client c s sp Src (Z.of_nat (length data)) /\ -1 <= level <= 9
       /\ 0 < bound < 2 ^ 32 /\ Z.of_nat (length data) <= 2 ^ 28 /\ bound = zc_bound z (Z.of_nat (length data)))
       /\ c2_extra c m p bound L Src (Z.of_nat (length data)))
    (fun r _ m' a0' =>
       let '(cret, cb) := r in
       a0' = wz cret
       /\ (cret = 0 ->
           bytes_at usegs m' (raddr p) (zbytes cb) /\ Forall (fun x => 0 <= x < 256) cb
           /\ Z.of_nat (length cb) <= bound /\ rw_cells usegs m' L [C8 (wz (Z.of_nat (length cb)))])).

(** the lx_env block list of a call at RtEnvLX: the owned blocks, then the caller's *)
Definition br_lb (c : rt_cl) (O : list (rgptr * Z)) : list block := map rblk O ++ rc_lb c.

Lemma br_env_lx : forall c s m O sp tp lo,
  rt_env c s m O sp tp lo -> exists errv, lx_env m s [] (br_lb c O) sp tp (rc_b c) lo errv (rc_canary c).
Proof. intros c s m O sp tp lo ((errv & H) & _). exists errv. exact H. Qed.

Lemma br_lx_env : forall c s m O sp tp lo errv,
  lx_env m s [] (br_lb c O) sp tp (rc_b c) lo errv (rc_canary c) -> lo <= bv_unsigned sp -> rt_env c s m O sp tp lo.
Proof. intros c s m O sp tp lo errv H HL. split; [exists errv; exact H| exact HL]. Qed.

Lemma br_in_owned : forall c (O1 O2 : list (rgptr * Z)) p n, In (fst p, snd p, n) (br_lb c (O1 ++ (p, n) :: O2)).
Proof.
  intros c O1 O2 p n. unfold br_lb. apply in_or_app. left. rewrite map_app. apply in_or_app. right. left. reflexivity.
Qed.

Lemma br_in_other : forall c (O1 O2 : list (rgptr * Z)) p n q, In q (O1 ++ O2) -> In (rblk q) (br_lb c (O1 ++ (p, n) :: O2)).
Proof.
  intros c O1 O2 p n q Hq. unfold br_lb. apply in_or_app. left. apply in_map.
  apply in_app_or in Hq. apply in_or_app. destruct Hq as [Hq|Hq]; [left; exact Hq| right; right; exact Hq].
Qed.

Lemma br_fp_in : forall (l : list (rgptr * Z)) a, ~ outside (fp_of raddr l) a ->
  exists q, In q l /\ raddr (fst q) <= a < raddr (fst q) + snd q.
Proof.
  intros l a. unfold fp_of. induction l as [|q l IH]; cbn [map outside]; [tauto|].
  intros Hx.
  destruct (Z_le_gt_dec (raddr (fst q)) a) as [H1|H1];
    [destruct (Z_lt_ge_dec a (raddr (fst q) + snd q)) as [H2|H2]|].
  - exists q. split; [left; reflexivity| lia].
  - destruct IH as (q' & Hq' & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists q'. split; [right; exact Hq'| exact Hr].
  - destruct IH as (q' & Hq' & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists q'. split; [right; exact Hq'| exact Hr].
Qed.

Hypothesis HND : RHEAP_blocks_nodup_stmt.
Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
Hypothesis HBR : RHEAP_block_range_stmt.

(** the destination block is apart from every other block of the call's list *)
Lemma br_dest_apart : forall s m c (O1 O2 : list (rgptr * Z)) p n b,
  RHEAP s (br_lb c (O1 ++ (p, n) :: O2)) m ->
  In b (map rblk (O1 ++ O2) ++ rc_lb c) ->
  blk_addr b + blk_size b <= snd p \/ snd p + n <= blk_addr b.
Proof using CE__ RN__ HND HBD.
  intros s m c O1 O2 p n b HP Hb.
  assert (PERM : Permutation (br_lb c (O1 ++ (p, n) :: O2)) ((fst p, snd p, n) :: (map rblk (O1 ++ O2) ++ rc_lb c))).
  { unfold br_lb. rewrite !map_app. cbn [map]. change (rblk (p, n)) with (fst p, snd p, n).
    rewrite <- !app_assoc. cbn [app]. apply Permutation_sym. apply Permutation_middle. }
  pose proof (RHEAP_perm _ _ _ _ HP PERM) as HP'.
  pose proof (heap_sep s [(fst p, snd p, n)] (map rblk (O1 ++ O2) ++ rc_lb c) m (fst p, snd p, n) b HND HBD HP'
                ltac:(left; reflexivity) Hb) as X.
  cbn [blk_addr blk_size fst snd] in X. lia.
Qed.

Hypothesis C2STMT : rcompress2_stmtR.
Hypothesis ZB : zb_eq.
Hypothesis C2REF : c2_refines.
Hypothesis CSTK : cstk RCCompress2 = ZC_WRAP_STACK.

(** zbytes (RtM2Defs: map (Z_to_bv 8)) undoes map bv_unsigned *)
Lemma zbytes_unsigned : forall bs : list byte, zbytes (map (fun b => bv_unsigned b) bs) = bs.
Proof.
  induction bs as [|b bs IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

(** live's compress2 contract (RtM2Defs) at RtEnvLX: the length cell's client and the destination's wr_at / bytes
    give what c2_extra asked; the source is empty or inside a caller block *)
Theorem rt_compress2_br : rt_compress2_spec z raddr rt_env rt_frame rt_client cstk.
Proof.
  unfold rt_compress2_spec, call_contract. intros O1 O2 p bound L Src level data.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM.
  destruct PRE as (-> & -> & -> & -> & -> & PLC & PLLO & PL8 & PLCL & SRC & SRCF & (SCL & SLE) & LV & BND & DLEN & EB & WRD
                   & (bsd & BSL & BSD)).
  destruct (br_env_lx _ _ _ _ _ _ _ ENV) as (errv & ENV').
  pose proof (proj2 ENV) as HLOsp.
  pose proof ENV' as (HP & _ & _ & _ & _ & _ & SPB & B63 & ST & LOC & LOG & _ & _ & _). cbn [app] in HP.
  pose proof (HBR _ _ _ _ HP (br_in_owned c O1 O2 p bound)) as (C0 & C16 & _ & CC & CI).
  cbn [blk_addr blk_size fst snd] in C0, CC, CI.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (LOSP' : lo <= bv_unsigned sp) by (rewrite CSTK in LOSP; unfold ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK in LOSP; lia).
  assert (CS0 : 0 < cstk RCCompress2) by (rewrite CSTK; unfold ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK; lia).
  (* the length cell is the caller's stack: a caller block lies below lo <= sp <= L *)
  assert (PLHI : L + 8 <= rc_b c).
  { destruct PLCL as [(_ & H)|[(b & Hb & B1 & B2)|(N8 & _)]]; [exact H| |lia].
    assert (Hb' : In b (br_lb c (O1 ++ (p, bound) :: O2))) by (unfold br_lb; apply in_or_app; right; exact Hb).
    destruct (HBR _ _ _ _ HP Hb') as (_ & _ & _ & BC & _). lia. }
  (* the destination's bytes, as a list of Z *)
  set (oldc := map (fun b => bv_unsigned b) bsd).
  assert (OLDL : rlen oldc = bound) by (unfold oldc, rlen, zlength; rewrite length_map; exact BSL).
  assert (DEST : u8arr usegs m (raddr p) (zbytes oldc)).
  { unfold oldc. rewrite zbytes_unsigned. split; [exact BSD| rewrite BSL; exact WRD]. }
  (* the              , or inside a caller block (a stack source would end above sp) *)
  assert (SRCB' : (Z.of_nat (length data) = 0 /\ (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= Src < 0x40000) \/ exists b, In b (br_lb c (O1 ++ (p, bound) :: O2))
                    /\ blk_addr b <= Src /\ Src + Z.of_nat (length data) <= blk_addr b + blk_size b).
  { destruct SCL as [(S1 & _)|[(b & Hb & B1 & B2)|(N0 & S1 & S2)]].
    - exfalso. lia.
    - right. exists b. split; [unfold br_lb; apply in_or_app; right; exact Hb| lia].
    - left. split; [exact N0|]. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.STATIC_SPLIT,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.GLOBALS_TOP in S1, S2. lia. }
  assert (NEQ' : Src + Z.of_nat (length data) <= raddr p \/ raddr p + bound <= Src).
  { destruct SCL as [(S1 & _)|[(b & Hb & B1 & B2)|(N0 & S1 & S2)]];
      [exfalso; lia| |unfold
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.STATIC_SPLIT,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Layout.GLOBALS_TOP in S1, S2; unfold
        raddr; lia].
    assert (Hb' : In b (map rblk (O1 ++ O2) ++ rc_lb c)) by (apply in_or_app; right; exact Hb).
    pose proof (br_dest_apart _ _ _ _ _ _ _ _ HP Hb') as X. unfold raddr. lia. }
  change (2 ^ 28) with 268435456 in DLEN.
  assert (EN : zlength data = Z.of_nat (length data)) by reflexivity.
  assert (ECL : bound = ZApiC.zc_bound the_zapiC (Z.of_nat (length data))) by (rewrite EB; apply ZB; lia).
  eapply implM_mono.
  { eapply (C2REF data bound level s _ _ LV ltac:(unfold rlen; lia) ECL SRCF).
    eapply (C2STMT ra sp gp tp t0 t1 t2 s0 s1 _ _ _ _ _ a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
              s (br_lb c (O1 ++ (p, bound) :: O2)) (fst p) (snd p) bound L Src (Z.of_nat (length data)) level oldc data
              lo (rc_b c) errv (rc_canary c));
      [ exact ENV' | exact (br_in_owned c O1 O2 p bound) | exact DEST | exact OLDL
      | exact PLC | exact PLLO | exact PLHI | exact PL8
      | exact SRC | exact SRCF | exact EN
      | exact SRCB'
      | exact NEQ'
      | lia | exact ECL | exact LV
      | rewrite <- CSTK; exact LOSP | exact SP16 | exact FRM
      | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity ]. }
  cbv beta. intros r1 s' ms' (r2 & PO & ->). destruct r2 as [[rc out] tout].
  unfold rcompress2_postR in PO.
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & -> &
                  ((errv' & ENV2) & FRM2 & PRES & ESO & EFA) & HA0 & Packed).
  apply Codec.compress_size in Packed.
  destruct Packed as (OUTA & ETO & [_ LOUT] & OUTF & PLC2 & RCR).
  cbn [fst snd] in OUTA, ETO, LOUT.
  change (u8arr usegs m' (raddr p) (to_bytes (ZHarness.zstore oldc 0 out))) in OUTA.
  change (tout = zlength out) in ETO. rewrite ETO in LOUT.
  cbn [fst snd] in *.
  unfold gz_post. do 15 eexists. exists F', fc', m'. split; [reflexivity|].
  split; [exact FRM2|].
  split; [exact (br_lx_env _ _ _ _ _ _ _ _ ENV2 HLOsp)|].
  split.
  { unfold rt_frame. split; [| split; [exact ESO| exact EFA]].
    eapply lx_pres_sub; [exact PRES|]. intros a (NX & HC). split.
    - cbn [rin_ivs fst snd] in NX |- *. intros [Hd|[Hl|[]]]; [| apply NX; left; exact Hl].
      destruct HC as [Hs|[(b & Hb & Hr)|(Hst & _)]].
      + lia.
      + assert (Hb' : In b (map rblk (O1 ++ O2) ++ rc_lb c)) by (apply in_or_app; right; exact Hb).
        pose proof (br_dest_apart _ _ _ _ _ _ _ _ HP Hb') as X. lia.
      + lia.
    - destruct HC as [Hs|[(b & Hb & Hr)|Hst]]; [left; exact Hs| right; left| right; right; exact Hst].
      exists b. split; [unfold br_lb; apply in_or_app; right; exact Hb| exact Hr]. }
  split.
  { unfold keeps. intros x Hx.
    destruct (br_fp_in _ _ Hx) as (q & Hq & Hr).
    assert (Hb : In (rblk q) (map rblk (O1 ++ O2) ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    pose proof (br_dest_apart _ _ _ _ _ _ _ _ HP Hb) as X. unfold rblk, raddr in X, Hr. cbn [blk_addr blk_size fst snd] in X.
    pose proof (br_in_other c O1 O2 p bound q Hq) as HbL.
    pose proof (HBR _ _ _ _ HP HbL) as (Q0 & _ & _ & QC & _). unfold rblk in QC. cbn [blk_addr blk_size fst snd] in QC.
    pose proof (bv_unsigned_in_range 64 x) as RX. unfold bv_modulus in RX. cbn in RX.
    rewrite <- (wa_unsigned_id x).
    apply (PRES (bv_unsigned x)); [lia|].
    split.
    - cbn [rin_ivs fst snd]. intros [Hd|[Hl|[]]]; lia.
    - right. left. exists (rblk q). split; [exact HbL| unfold rblk; cbn [blk_addr blk_size fst snd]; exact Hr]. }
  cbv beta iota.
  assert (LO : (length out <= length oldc)%nat) by (unfold rlen, zlength in *; lia).
  pose proof OUTA as (OUTB & OUTW).
  split; [rewrite HA0; unfold wint, MallocRep.wz; apply Z_to_bv_mod64|].
  split.
  { intros _.
    rewrite zstore0_app in OUTA by exact LO. unfold to_bytes in OUTA. rewrite map_app in OUTA.
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u8arr_app in OUTA. destruct
      OUTA as [(OB & _) _].
    split; [exact OB|]. split; [exact OUTF|]. split; [unfold zlength in LOUT; lia|].
    rewrite ETO in PLC2. exact PLC2. }
  (* r5: p's whole block stays writable and holds bytes, on every return (W5P's post: the block's u8arr) *)
  match type of OUTB with
  | bytes_at _ _ _ ?bs =>
      assert (LBY : Z.of_nat (length bs) = bound)
        by (rewrite zstore0_app by exact LO; unfold to_bytes; rewrite length_map, length_app, length_skipn;
            unfold rlen, zlength in OLDL; lia);
      rewrite LBY in OUTW; split; [exact OUTW|]; split; [exists bs; split; [exact LBY| exact OUTB]|]
  end.
  (* G380 route (E): compress2 of the EMPTY input gives one of rt_empty_streams (the model, by computation) *)
  intros RC0 D0. subst data. unfold c2_rcr in RCR. cbn [fst snd] in RCR. cbn [length Z.of_nat] in ECL.
  destruct RCR as [EQ|EQ].
  - injection EQ as E1 _ _. rewrite E1 in RC0. unfold Z_MEM_ERROR in RC0. lia.
  - rewrite ECL in EQ. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.U.Zc_empty.c2_empty_in
    level LV out tout rc EQ).
Qed.

(** ** uncompress2 *)

(** rzc_spec's uncompress2 arm refines W5P's uncompress2Mr (result (code, bytes, *destLen, *sourceLen)) to
    (code, bytes, *sourceLen); on Z_OK the bytes are bytes and their count is *destLen (model facts) *)
Definition u2_refines : Prop :=
  forall (cb : list Z) (n : Z) (s : PState) (ms : machine_state)
         (Q : Z * list Z * Z * Z -> PState -> machine_state -> Prop),
    0 < n <= 268435456 -> rlen cb <= 1073741824 -> Forall (fun x => 0 <= x < 256) cb ->
    implM usegs (uncompress2Mr n cb (rlen cb)) s Q ms ->
    implM usegs (zc_uncompress2 z cb n) s
          (fun r1 s' ms' => exists r2, Q r2 s' ms'
             /\ r1 = (fst (fst (fst r2)), snd (fst (fst r2)), snd r2)
             /\ (fst (fst (fst r2)) = 0 ->
                 rlen (snd (fst (fst r2))) = snd (fst r2) /\ Forall (fun x => 0 <= x < 256) (snd (fst (fst r2))))) ms.

(** what W5P's uncompress2 walk reads that RtM2Defs r1's pre leaves out; [0 < n] is the destLen = 0 gap (LATER,
             ), not a narrowing of the final contract *)
Definition u2_extra (c : rt_cl) (m : mem) (q p : rgptr) (n bound L1 L2 : Z) (cb : list Z) : Prop :=
  0 < n
  /\ L1 + 8 <= rc_b c /\ L1 mod 8 = 0 /\ L2 + 8 <= rc_b c /\ L2 mod 8 = 0 /\ (L1 + 8 <= L2 \/ L2 + 8 <= L1)
  /\ bound <= 1073741824
  /\ (exists uc : list Z, rlen uc = n /\ u8arr usegs m (raddr q) (zbytes uc))
  /\ (exists cbt : list Z, rlen cbt = bound /\ Forall (fun x => 0 <= x < 256) cbt /\ u8arr usegs m (raddr p) (zbytes cbt)
                           /\ firstn (length cb) cbt = cb).

Definition rt_uncompress2_spec_x : Prop :=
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
       /\ u2_extra c m q p n bound L1 L2 cb)
    (fun r _ m' a0' =>
       let '(uret, outb, slen) := r in
       a0' = wz uret
       /\ (uret = 0 ->
           bytes_at usegs m' (raddr q) (zbytes outb) /\ Forall (fun x => 0 <= x < 256) outb
           /\ Z.of_nat (length outb) <= n
           /\ rw_cells usegs m' L1 [C8 (wz (Z.of_nat (length outb)))] /\ rw_cells usegs m' L2 [C8 (wz slen)])).

Lemma br_ids_ne : forall s m c (O1 O2 O3 : list (rgptr * Z)) q k p b,
  RHEAP s (br_lb c (O1 ++ (q, k) :: O2 ++ (p, b) :: O3)) m -> fst q <> fst p.
Proof using CE__ RN__ HND.
  intros s m c O1 O2 O3 q k p b HP E.
  pose proof (HND _ _ _ HP) as ND.
  assert (EL : map blk_id (br_lb c (O1 ++ (q, k) :: O2 ++ (p, b) :: O3))
               = map blk_id (map rblk O1) ++ fst q :: map blk_id (map rblk O2 ++ rblk (p, b) :: map rblk O3 ++ rc_lb c)).
  { unfold br_lb. rewrite !map_app. cbn [map]. rewrite !map_app. cbn [map blk_id rblk fst snd].
    repeat (rewrite <- app_assoc; cbn [app]). reflexivity. }
  rewrite EL in ND. apply NoDup_remove_2 in ND. apply ND. apply in_or_app. right.
  rewrite map_app. apply in_or_app. right. cbn [map]. left. cbn [blk_id rblk fst]. symmetry. exact E.
Qed.

Hypothesis U2STMT : runcompress2_stmtW.
Hypothesis U2REF : u2_refines.
Hypothesis CSTKU : cstk RCUncompress2 = ZC_U2W_STACK.

Theorem rt_uncompress2_br : rt_uncompress2_spec_x.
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
      | exact (br_ids_ne _ _ _ _ _ _ _ _ _ _ HP)
      | lia | exact BNDB
      | rewrite <- CSTKU; exact LOSP | exact SP16 | exact FRM
      | reflexivity | reflexivity | reflexivity | reflexivity ]. }
  cbv beta. intros r1 s' ms' (r2 & PO & -> & OK). destruct r2 as [[[rc out] tout] sl'].
  cbn [fst snd] in OK |- *.
  unfold runcompress2_post in PO.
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
        pose proof (br_dest_apart _ _ _ _ _ _ _ _ HP Hb') as X. lia.
      + lia.
    - destruct HC as [Hs|[(b & Hb & Hr)|Hst]]; [left; exact Hs| right; left| right; right; exact Hst].
      exists b. split; [unfold br_lb; apply in_or_app; right; exact Hb| exact Hr]. }
  split.
  { unfold keeps. intros x Hx.
    destruct (br_fp_in _ _ Hx) as (q' & Hq & Hr).
    assert (Hb : In (rblk q') (map rblk (O1 ++ O2 ++ (p, bound) :: O3) ++ rc_lb c)) by (apply in_or_app; left; apply in_map; exact Hq).
    pose proof (br_dest_apart _ _ _ _ _ _ _ _ HP Hb) as X. unfold rblk, raddr in X, Hr. cbn [blk_addr blk_size fst snd] in X.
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
  intros RC0. destruct (OK RC0) as (EL & OF).
  assert (LO : (length out <= length uc)%nat) by (unfold rlen, zlength in *; lia).
  rewrite zstore0_app in OUTA by exact LO. unfold to_bytes in OUTA. rewrite map_app in OUTA.
  apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Z_dview.u8arr_app in OUTA. destruct
    OUTA as [(OB & _) _].
  split; [exact OB|]. split; [exact OF|]. split; [unfold zlength in LOUT; lia|].
  split; [unfold rlen in EL; rewrite EL; exact PLC2| exact PSC2].
Qed.

(** ** compressBound (a leaf) *)

Hypothesis CBSTMT : compressBound_stmtR.

Theorem rt_bound_br : rt_bound_spec z raddr rt_env rt_frame cstk.
Proof.
  unfold rt_bound_spec, call_contract. intros O len Hlen.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo.
  intros ENV PRE LOSP SP16 FRM. cbv beta in PRE. subst a0.
  destruct ENV as ((errv & ENV') & HLOsp).
  pose proof ENV' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI).
  change (2 ^ 28) with 268435456 in Hlen.
  apply implM_ret.
  eapply evt_mono.
  { eapply (CBSTMT ra sp gp tp t0 t1 t2 s0 s1 _ a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m len);
      [ lia | reflexivity | exact MI ]. }
  intros ms' (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & -> & HA0).
  unfold gz_post. do 15 eexists. exists F, fc, m. split; [reflexivity|].
  split; [exact FRM|]. split; [split; [exists errv; exact ENV'| exact HLOsp]|].
  split; [unfold rt_frame; split; [intros a _ _; split; [reflexivity| tauto]| split; reflexivity]|].
  split; [intros x _; split; [reflexivity| tauto]|].
  pose proof (ZApiOkCR.bound_R len ltac:(lia)) as (BL & BH). unfold ZApiOkCR.RZ_MAX in BH.
  rewrite (ZB len ltac:(lia)).
  split; [rewrite HA0; reflexivity|].
  change (ZApiC.zc_bound the_zapiC len) with (ZApiC.zc_bound ZApiInstC.zinstC len). lia.
Qed.

End Br.
