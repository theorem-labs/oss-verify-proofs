(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IBrRTU - the U twin (UBSan round-trip image RtImageU) of plain live             (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            ((R'),           s3:           's ovl/mr RtM2ZDefs r10): the room's whole block's writability
  [wr_at usegs m (NoAsan.ZL2.RtMSpec.gaddr pq) kq] ends the pre and the post (                ). *)
(* unit-d            (RtEnvLX r3,           s1): rt_client's third case, an empty range at a static address (                ). *)
(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IBrRT.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d            (W6 restate,          ): copy of             md5                                  by                   ; module paths of the W6 cone moved W5R -> W6 (1 refs); flush bound 0..4 -> 0..6 (0). *)
(* unit-d            (W6 + the next_in = NULL case): the pre's NAMED premises are GONE: fl <= 4 (W6's flush 0..6,
   window IR) and P <> 0 (Zr_inflate_top_rgM's P = 0 case). rt_inflate_specU is now           's rt_inflate_spec
   (ovl/gw ZL2W/RtM2ZDefs.v) word for word but for the instance's names. *)
(* unit-d            (M0 inflate bridge, the rt_inflate arm):           's rt_inflate_spec (ZL2W/RtM2ZDefs r5
           ), stated here at the RtEnvLX instance over rzc_spec (rt_inflate_specU, word for word but for the instance's
   names), from W5R's region-form inflate statement at any totals
     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zr_closed_rgM.inflate_closedGR_PM), route
     (A)'s step
   (IStepE.istep / ask_agree), IWb15 (the ask is 32768 bytes), IBrEnv (the stream's blocks) and IBrProg (rzc_spec's arm
   is W5R's program, then the model's answer).
   NAMED premises, in the pre's last conjunct until they land: fl <= 4 (W6, g-residue: Z_BLOCK / Z_TREES) and P <> 0
   (the next_in = NULL case, unit-d). Section hypothesis ITOT: the model's stream totals after a call (to discharge).
   NEW file. *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.Ceiling ubsan_halts.Lib.Exec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.P.Z_deflate.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import NoAsan.M0J.IStepK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IRepU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.IWb15.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrEnvU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import UbsanHalts.M0J.IBrProgU.
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
#[local] Transparent the_zapi.

(** ** small facts *)
Lemma bytes_mod_id : forall l : list Z, Forall (fun x => 0 <= x < 256) l -> map (fun v => v mod 256) l = l.
Proof.
  induction l as [|v l IH]; intros H; [reflexivity|]. inversion H as [|? ? Hv Hl]; subst.
  cbn [map]. rewrite (Z.mod_small v 256 Hv). rewrite (IH Hl). reflexivity.
Qed.

Lemma zstore0_appU : forall (bs old : list Z), (length bs <= length old)%nat -> zstore old 0 bs = bs ++ skipn (length bs) old.
Proof.
  intros bs old HL. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.P.Z_deflate.zstore_split
    bs [] old HL) as E.
  cbn [app length Z.of_nat] in E. exact E.
Qed.

(** the instance's zreps: W5R's inflate representation (no deflate stream is read here) *)
Definition RI : zreps.
Proof.
  refine (mkZreps (fun _ _ _ _ => False) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.zr_i_def _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.zr_i_def_frame _ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.zr_i_def_stream);
    intros; contradiction.
Defined.

Section Br.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (NoAsan.ZL2.RtMSpec.rzc_spec cu u2win).
Variable istk : Z.
Hypothesis ISTK : istk = Z_INFLATE_STACK.

Definition in_ownedU (O : list (NoAsan.ZL2.RtMSpec.gptr * Z)) (A n : Z) : Prop :=
  exists p k, In (p, k) O /\ NoAsan.ZL2.RtMSpec.gaddr p <= A /\ A + n <= NoAsan.ZL2.RtMSpec.gaddr p + k.
Definition zbytesU (l : list Z) : list byte := map (fun x => Z_to_bv 8 x) l.
Definition rwintU (x : Z) : word := wz (x mod 2 ^ 64).

Local Notation call := (call_contract usegs rt_env rt_frame).

(**           's rt_inflate_spec (r5) at this instance; the pre's last conjunct is the NAMED premises *)
Definition rt_inflate_specU : Prop :=
  forall (O1 O2 : list (NoAsan.ZL2.RtMSpec.gptr * Z)) (pq : NoAsan.ZL2.RtMSpec.gptr) (kq : Z) (is : IRealS.istate
    NoAsan.ZL2.RtMSpec.gptr) (S P Q room fl : Z)
         (iin : list Z) (p1 p2 : list byte),
  call Z_INFLATE istk ((O1 ++ (pq, kq) :: O2) ++ isown is) (zc_icall z is iin room fl)
    [(S, S + 112)] ((P, P + rlen iin) :: fp_of NoAsan.ZL2.RtMSpec.gaddr (O1 ++ O2))
    (fun r => (O1 ++ (pq, kq) :: O2) ++ isown (snd (fst (fst r))))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz S /\ a1 = wz fl /\ isr is m S
       /\ rw_cells usegs m S (zs_pub P (rlen iin) (zc_itin z is) Q room (zc_itout z is) p1 p2)
       /\ bytes_at usegs m P (zbytesU iin) /\ Forall (fun x => 0 <= x < 256) iin
       /\ (iin = [] \/ (in_ownedU (O1 ++ O2) P (rlen iin) /\ (P + rlen iin <= Q \/ Q + room <= P)))
       /\ NoAsan.ZL2.RtMSpec.gaddr pq <= Q /\ Q + room <= NoAsan.ZL2.RtMSpec.gaddr pq + kq /\ wr_at usegs m Q room
       /\ bv_unsigned sp <= S /\ 0 <= rlen iin < 2 ^ 31 /\ 0 <= room < 2 ^ 31 /\ 0 <= fl <= 6
       /\ 0 <= P /\ P + rlen iin < 2 ^ 64 /\ 0 <= Q /\ Q + room < 2 ^ 64
       /\ (iin = [] -> P = 0 \/ (in_ownedU (O1 ++ O2) P 0 /\ (P <= Q \/ Q + room <= P)))
       /\ (rt_client c s sp S 112 /\ S mod 8 = 0) /\ wr_at usegs m (NoAsan.ZL2.RtMSpec.gaddr pq) kq)
    (fun r s' m' a0' =>
       let '(rc, is1, used, outb) := r in
       a0' = rwintU rc /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ isr is1 m' S
       /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> zc_itin z is1 = (zc_itin z is + used) mod 2 ^ 64)
       /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> zc_itout z is1 = (zc_itout z is + rlen outb) mod 2 ^ 64)
       /\ (exists p1' p2' : list byte,
             rw_cells usegs m' S (zs_pub (P + used) (rlen iin - used) (zc_itin z is1) (Q + rlen outb) (room - rlen outb)
                                       (zc_itout z is1) p1' p2'))
       /\ bytes_at usegs m' Q (zbytesU outb) /\ Forall (fun x => 0 <= x < 256) outb
       /\ 0 <= used <= rlen iin /\ rlen outb <= room /\ (exists j : list byte, rw_cells usegs m' S [CB 112 j])
       /\ wr_at usegs m' (NoAsan.ZL2.RtMSpec.gaddr pq) kq).

(** ** the env's blocks *)
Lemma lb_room : forall c (O1 O2 : list (NoAsan.ZL2.RtMSpec.gptr * Z)) pq kq, In (rblk (pq, kq)) (map rblk (O1 ++ (pq,
  kq) :: O2) ++ rc_lb c).
Proof. intros. apply in_or_app. left. apply in_map. apply in_or_app. right. left. reflexivity. Qed.

Lemma lb_other : forall c (O1 O2 : list (NoAsan.ZL2.RtMSpec.gptr * Z)) pq kq q, In q (O1 ++ O2) ->
  In (rblk q) (map rblk (O1 ++ (pq, kq) :: O2) ++ rc_lb c).
Proof.
  intros c O1 O2 pq kq q Hq. apply in_or_app. left. apply in_map.
  apply in_app_or in Hq. apply in_or_app. destruct Hq as [Hq|Hq]; [left; exact Hq| right; right; exact Hq].
Qed.

Lemma lb_caller : forall c (O : list (NoAsan.ZL2.RtMSpec.gptr * Z)) b, In b (rc_lb c) -> In b (map rblk O ++ rc_lb c).
Proof. intros c O b Hb. apply in_or_app. right. exact Hb. Qed.

(** the room's block is apart from every other block of the env's list *)
Lemma room_apart : forall s m (OW RC : list block) (O1 O2 : list (NoAsan.ZL2.RtMSpec.gptr * Z)) pq kq b,
  RHEAP s (OW ++ map rblk (O1 ++ (pq, kq) :: O2) ++ RC) m ->
  In b (OW ++ map rblk (O1 ++ O2) ++ RC) ->
  blk_addr b + blk_size b <= snd pq \/ snd pq + kq <= blk_addr b.
Proof.
  intros s m OW RC O1 O2 pq kq b HP Hb.
  assert (PERM : Permutation (OW ++ map rblk (O1 ++ (pq, kq) :: O2) ++ RC) ((fst pq, snd pq, kq) :: (OW ++ map rblk (O1 ++ O2) ++ RC))).
  { rewrite !map_app. cbn [map]. change (rblk (pq, kq)) with (fst pq, snd pq, kq).
    apply Permutation_sym.
    replace (OW ++ (map rblk O1 ++ (fst pq, snd pq, kq) :: map rblk O2) ++ RC)
      with ((OW ++ map rblk O1) ++ (fst pq, snd pq, kq) :: (map rblk O2 ++ RC)) by (rewrite <- !app_assoc; reflexivity).
    replace (OW ++ (map rblk O1 ++ map rblk O2) ++ RC) with ((OW ++ map rblk O1) ++ (map rblk O2 ++ RC))
      by (rewrite <- !app_assoc; reflexivity).
    apply Permutation_middle. }
  pose proof (RHEAP_perm _ _ _ _ HP PERM) as HP'.
  pose proof (heap_sep s [(fst pq, snd pq, kq)] (OW ++ map rblk (O1 ++ O2) ++ RC) m (fst pq, snd pq, kq) b
                RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof HP' ltac:(left; reflexivity) Hb) as X.
  cbn [blk_addr blk_size fst snd] in X. lia.
Qed.

(** the stream is in the caller's frame: a caller block lies at or below lo <= sp <= S *)
Lemma strm_frame : forall c s m (L : list block) sp lo S,
  RHEAP s L m -> (forall b, In b (rc_lb c) -> In b L) -> alloc_ceiling <= lo -> lo <= bv_unsigned sp ->
  rt_client c s sp S 112 -> bv_unsigned sp <= S -> S mod 8 = 0 -> strm_in_frame sp S (rc_b c).
Proof.
  intros c s m L sp lo S HP HL LOC LO CLI SPS S8.
  unfold strm_in_frame, ZS_SIZEOF. destruct CLI as [(C1 & C2)|[(b & Hb & B1 & B2)|(N0 & _)]].
  - split; [exact SPS|]. split; [exact C2| exact S8].
  - exfalso. pose proof (RHEAP_block_range_proof _ _ _ _ HP (HL b Hb)) as (_ & _ & _ & X1 & _). lia.
  - exfalso. lia.
Qed.

(** isr from W5R's representation at the stream's blocks and route (A)'s relation *)
Lemma isr_of_rep : forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) x s_z m S,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.zr_i_def m S (iblks i) x -> IREL2 i x s_z -> isr i m S.
Proof.
  intros i x s_z m S ZR HR. apply (isr_intro i m S x s_z ZR HR).
  pose proof ZR as (s_a & L & w0 & sp0 & ES & EL & HWa & _ & IRa & _).
  pose proof HR as (IRz & _).
  unfold ubsan_halts.ZG.ZTaintI.IREL, ubsan_halts.ZG.RefInflateEqU.ICALL, ubsan_halts.ZG.RefInflateEqD.IEQ in IRa, IRz.
    cbv zeta in IRa, IRz.
  destruct IRa as (((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLa & _) & _) & _).
  destruct IRz as (((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLz & _) & _) & _).
  assert (EW : IRealS.ii_w i = None <-> w0 = None).
  { unfold iblks, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.iblk_list in EL.   (* [C] W5N's block list *)
    destruct (IRealS.ii_w i) as [p|]; destruct w0 as [q|]; cbn [option_map app] in EL;
      split; intros E; try reflexivity; try discriminate E; discriminate EL. }
  rewrite EW, HWa, <- BLa, BLz. reflexivity.
Qed.

(** fp_of's intervals: a point not outside them lies in one of the blocks *)
Lemma fp_in : forall (l : list (NoAsan.ZL2.RtMSpec.gptr * Z)) a, ~ outside (fp_of NoAsan.ZL2.RtMSpec.gaddr l) a ->
  exists q, In q l /\ NoAsan.ZL2.RtMSpec.gaddr (fst q) <= a < NoAsan.ZL2.RtMSpec.gaddr (fst q) + snd q.
Proof.
  intros l a. unfold fp_of. induction l as [|q l IH]; cbn [map outside]; [tauto|].
  intros Hx.
  destruct (Z_le_gt_dec (NoAsan.ZL2.RtMSpec.gaddr (fst q)) a) as [H1|H1];
    [destruct (Z_lt_ge_dec a (NoAsan.ZL2.RtMSpec.gaddr (fst q) + snd q)) as [H2|H2]|].
  - exists q. split; [left; reflexivity| lia].
  - destruct IH as (q' & Hq' & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists q'. split; [right; exact Hq'| exact Hr].
  - destruct IH as (q' & Hq' & Hr); [intros Ho; apply Hx; split; [lia| exact Ho]|].
    exists q'. split; [right; exact Hq'| exact Hr].
Qed.

(** ** The model facts of one call (Section hypothesis, discharged separately): the answer's code is a C int, the
    output is bytes, the input taken and the output given fit the call, and the stream totals move mod 2^64 *)
Definition zfacts : Prop :=
  forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) (inb : list Z) (ao : Z) (a : option (NoAsan.ZL2.RtMSpec.gptr * list
    Z)) (fl : Z) x s_z,
    IREL2 i x s_z -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_head (IRealS.ii_x i) = 0 -> IRealS.izc_ok inb ao = true
      ->
    (IRealS.ii_w i = None -> iaskL i inb ao fl <> None -> a <> None) ->
    let '(i1, used, outb, rc, _) := zstepL i inb ao a fl in
    - 2 ^ 31 <= rc < 2 ^ 31 /\ Forall (fun b => 0 <= b < 256) outb
    /\ 0 <= used <= rlen inb /\ rlen outb <= ao
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> IRealS.i_tout i1 = (IRealS.i_tout i + rlen outb) mod 2 ^ 64)
    /\ (rc <> 2 -> rc <> -4 -> rc <> -2 -> IRealS.i_tin i1 = (IRealS.i_tin i + used) mod 2 ^ 64).

Hypothesis ZFACTS : zfacts.

End Br.
