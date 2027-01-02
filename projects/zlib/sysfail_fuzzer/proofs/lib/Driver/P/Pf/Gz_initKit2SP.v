(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate Gz_initKit2SP to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/F_printf_core_common.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS GzWrite_m GzRunFacts GzWriteRunPf GzMallocCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzWriteS GzOpenS ZliftSKitP GzWriteDS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWriteRun GzErrorRun GzPathS GzRunS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzWalkKitFrameP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzWriteDS GzCallConcP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import Gz_initWalkSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzMallocCalleeP GzFreeCalleeP GzErrLocP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzRpresLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree F_fmt_fp_lib.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module GKF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitFrameP.
Module GLS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzLiftSeqP.
Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.
Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation wz z := (Z_to_bv 64 z).



Ltac gzi_arith T :=
  lazymatch T with
  | ?A /\ ?B => gzi_arith A; gzi_arith B
  | ?A \/ ?B => gzi_arith A; gzi_arith B
  | ~ ?A => gzi_arith A
  | @eq Z _ _ => idtac
  | @eq nat _ _ => idtac
  | @eq N _ _ => idtac
  | @eq bool _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | le _ _ => idtac
  | lt _ _ => idtac
  | True => idtac
  | False => idtac
  end.
 
Ltac gzi_arith_nd T :=
  lazymatch T with
  | ?A /\ ?B => gzi_arith_nd A; gzi_arith_nd B
  | ~ ?A => gzi_arith A
  | @eq Z _ _ => idtac
  | @eq nat _ _ => idtac
  | @eq N _ _ => idtac
  | @eq bool _ _ => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  | le _ _ => idtac
  | lt _ _ => idtac
  | True => idtac
  | False => idtac
  end.


Ltac lia_c :=
  first [ solve [ repeat match goal with
                         | H : ?T |- _ =>
                             lazymatch type of T with
                             | Prop => tryif gzi_arith_nd T then revert H else clear H
                             | _ => revert H
                             end
                         end; intros; lia ]
        | repeat match goal with
                 | H : ?T |- _ =>
                     lazymatch type of T with
                     | Prop => tryif gzi_arith T then revert H else clear H
                     | _ => revert H
                     end
                 end; intros; lia ].



Lemma gzi_msg_ro : ro_bytes_b psegsS AddrPS.a_gz_init_1 (zbytes (GzWrite_m.MSG_OOM ++ [0])) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gzi_msg_len : Z.of_nat (length GzWrite_m.MSG_OOM) = 13.
Proof. vm_compute. reflexivity. Qed.
Definition gzi_slack : list byte :=
  map (fun i => match seg_rom psegsS (Mem.wa (AddrPS.a_gz_init_1 + 14 + Z.of_nat i)) with
                | Some b => b | None => Z_to_bv 8 0 end)
      (seq 0 (Z.to_nat ((- (AddrPS.a_gz_init_1 + 14)) mod 8))).
Lemma gzi_slack_ro : ro_bytes_b psegsS (AddrPS.a_gz_init_1 + 14) gzi_slack = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gzi_slack_len : (- (AddrPS.a_gz_init_1 + 14)) mod 8 = Z.of_nat (length gzi_slack).
Proof. vm_compute. reflexivity. Qed.
Lemma gzi_slack_le : Z.of_nat (length gzi_slack) <= 8.
Proof. vm_compute. intros H; discriminate H. Qed.
Lemma gzi_msg_roaddr : forall x, AddrPS.a_gz_init_1 <= x < AddrPS.a_gz_init_1 + 14 + Z.of_nat (length gzi_slack) ->
  Mem.ro_addr psegsS (Z_to_bv 64 x) = true.
Proof.
  intros x Hx.
  assert (FB : forallb (fun i => Mem.ro_addr psegsS (Z_to_bv 64 (AddrPS.a_gz_init_1 + Z.of_nat i)))
                 (seq 0 (14 + length gzi_slack)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in FB.
  specialize (FB (Z.to_nat (x - AddrPS.a_gz_init_1)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in FB by lia_c. replace (AddrPS.a_gz_init_1 + (x - AddrPS.a_gz_init_1)) with x in FB by lia_c. exact FB.
Qed.
Lemma gzi_msg_chars : Forall (fun c => 0 < c < 256) GzWrite_m.MSG_OOM.
Proof.
  assert (FB : forallb (fun c => (0 <? c) && (c <? 256)) GzWrite_m.MSG_OOM = true) by (vm_compute; reflexivity).
  apply Forall_forall. rewrite forallb_forall in FB. intros c Hc. specialize (FB c Hc).
  apply andb_prop in FB. destruct FB as [F1 F2]. apply Z.ltb_lt in F1, F2. lia.
Qed.
Lemma gzi_msg_lo47 : AddrPS.a_gz_init_1 + 14 + 8 <= 2 ^ 47.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

 
Lemma gzi_rheap_tls : forall {rc : runConstT}, GC.GZ_RHEAP_TLS CC.gzc_RHEAP CC.gzc_RATP.
Proof. intros rc. exact GzRpresLawsP.gz_rheap_tls_P. Qed.

 
Lemma gzi_state_below : forall {rc : runConstT} (st : PState) (LB LBL : list block) (m : mem) (d : DS) (p : Z) (g : gzst),
  CC.gzc_RHEAP st (LB ++ LBL) m ->
  gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (CC.gzc_bmap (DState.d_blocks d) LBL) p g ->
  gz_in_heap (CC.gzc_bmap (DState.d_blocks d) LBL) g LBL ->
  0 < p /\ p + 248 <= ATOP.
Proof.
  intros rc st LB LBL m d p g HR Hrep (_ & HIN & _).
  destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & (k & Hk & Ek & Sk) & _).
  assert (Hself : In (gz_self g) (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity).
  destruct (HIN _ Hself) as (k' & Hk' & Ik'). rewrite Hk in Hk'. injection Hk' as <-.
  pose proof (CC.gzc_rheap_pos st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact Ik')) as KP.
  pose proof (CC.gzc_rheap_below st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact Ik')) as KB.
  split; lia.
Qed.



Lemma gzi_fp_in_blks : forall (LB LBL : list block) (m : mem) (d : DS) (p : Z) (g : gzst) (a : Z),
  gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (CC.gzc_bmap (DState.d_blocks d) LBL) p g ->
  gz_in_heap (CC.gzc_bmap (DState.d_blocks d) LBL) g LBL ->
  gzfp (CC.gzc_bmap (DState.d_blocks d) LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a.
Proof.
  intros LB LBL m d p g a Hrep (_ & HIN & _) [Ha|(b & k & Hb & _ & Hk & Hr)].
  - destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & HA & HN) & _).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & Hk1 & HI).
    rewrite Hk in Hk1. injection Hk1 as <-. exists k. split; [apply in_or_app; right; exact HI| lia].
  - destruct (HIN b Hb) as (k1 & Hk1 & HI). rewrite Hk in Hk1. injection Hk1 as <-.
    exists k. split; [apply in_or_app; right; exact HI| exact Hr].
Qed.

Lemma gzi_fp_below : forall {rc : runConstT} (st : PState) (LB LBL : list block) (m : mem) (d : DS) (p : Z) (g : gzst)
  (a : Z),
  CC.gzc_RHEAP st (LB ++ LBL) m ->
  gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (CC.gzc_bmap (DState.d_blocks d) LBL) p g ->
  gz_in_heap (CC.gzc_bmap (DState.d_blocks d) LBL) g LBL ->
  gzfp (CC.gzc_bmap (DState.d_blocks d) LBL) p g a -> 0 <= a < ATOP.
Proof.
  intros rc st LB LBL m d p g a HR Hrep HH HF.
  destruct (gzi_fp_in_blks LB LBL m d p g a Hrep HH HF) as (k & Hk & Hr).
  destruct (CC.gzc_rheap_below st (LB ++ LBL) m k HR Hk) as (B0 & B1 & B2). lia.
Qed.

 
Lemma gzi_rest_keep : forall (m m' : mem) (LB LBL : list block) (bl : list (N * (bptr * Z))) (p : Z) (g : gzst)
  (pa ma ia oa ia' oa' : Z),
  (forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a /\ ~ (p <= a < p + 248)) ->
     rw_cells psegsS m A cs -> rw_cells psegsS m' A cs) ->
  gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (CC.gzc_bmap bl LBL) p g pa ma ia oa ->
  gz_apart (CC.gzc_bmap bl LBL) g p ->
  gz_bufs g = false -> gz_strm g = GzNoStrm -> gz_in g = None -> gz_out g = None ->
  gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m' (CC.gzc_bmap bl LBL) p g pa ma ia' oa'.
Proof.
  intros m m' LB LBL bl p g pa ma ia oa ia' oa' K (PB & PC & MO & BF & SO) HAP HB HS HI HO.
  assert (IB : forall b a n, In b (gz_owned g) -> blk_is (CC.gzc_bmap bl LBL) b a n -> forall x, a <= x < a + n ->
                 GC.gz_in_blks (LB ++ LBL) x /\ ~ (p <= x < p + 248)).
  { intros b a n Hown (k & Hk & Ea & Hn) x Hx. split.
    - exists k. split; [apply in_or_app; right; exact (LibBlkMap.bmap_In _ _ _ _ Hk)| lia].
    - destruct (HAP b k Hown Hk); lia. }
  split; [exact PB|]. split.
  { apply K; [| exact PC]. intros a Ha.
    apply (IB _ _ _ ltac:(unfold gz_owned, gz_blks; cbn [tl app]; left; reflexivity) PB).
    cbn [cells_size csize] in Ha. lia. }
  split.
  { unfold msg_ok in *. destruct (gz_msg g) as [|b s] eqn:EMS; [exact MO|]. destruct MO as (E & BI & C).
    split; [exact E|]. split; [exact BI|]. apply K; [| exact C]. intros a Ha.
    apply (IB _ _ _ ltac:(unfold gz_owned, gz_blks; rewrite HI, HO, EMS; cbn [tl app]; right; left; reflexivity) BI).
    cbn [cells_size csize] in Ha. lia. }
  split; [intros H; rewrite HB in H; discriminate H|].
  unfold gz_strm_ok. rewrite HS. exact I.
Qed.

 
Lemma gzi_tls_below : forall {rc : runConstT}, @GC.GZ_TLS_BELOW rc CC.gzc_RATP.
Proof.
  intros rc. unfold GC.GZ_TLS_BELOW. pose proof (@ATOP_lo rc) as AL.
  rewrite unsigned_lit by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP; lia). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMallocRep.RATP. lia.
Qed.

 
Lemma gzi_depths : 16 <= GzWriteDS.GZINIT_DEPTH_P /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_iface.RMALLOC_STACK + 16 <= GzWriteDS.GZINIT_DEPTH_P.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma gzi_depths2 : 0 <= GzWriteDS.GZERROR_DEPTH_P /\ GzWriteDS.GZERROR_DEPTH_P + 16 <= GzWriteDS.GZINIT_DEPTH_P.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

 
Lemma gzi_msg_img : AddrPS.img_lo <= AddrPS.a_gz_init_1 /\ AddrPS.a_gz_init_1 + 14 + 8 <= AddrPS.img_hi.
Proof. split; apply Z.leb_le; vm_compute; reflexivity. Qed.

 
Lemma gzi_errx_fp : forall (L : N -> option block) (m : mem) (p : Z) (g : gzst) (a : Z),
  gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m L p g -> GzOpenS.gz_error_x L p g a -> gzfp L p g a.
Proof.
  intros L m p g a Hrep [Ha|[Ha|(b & HF & (b' & k & Hb' & Hk & Hr))]]; [left; lia| left; lia|].
  destruct Hb' as [<-|[]].
  destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & HS & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP).
  unfold gz_msg_freed in HF. destruct (gz_msg g) as [|b0 s0] eqn:EM; [discriminate HF|].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as <-.
  pose proof (in_owned_msg g b0 s0 EM) as HO.
  right. exists b0, k. split; [change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HO|].
  split; [exact (owned_not_self L g p b0 HAP HS HO)|]. split; [exact Hk| exact Hr].
Qed.

 
Lemma gzi_bmap_in : forall (bl : list (N * (bptr * Z))) (LBL : list block) (x : N) (k : block),
  LibBlkMap.bmap bl LBL x = Some k -> In x (map fst bl).
Proof.
  induction bl as [|[b' pq] bl IH]; intros [|k0 LBL] x k H; cbn in H; try discriminate H.
  revert H. destruct (N.eqb_spec b' x) as [->|_]; intros H; [left; reflexivity| right; exact (IH _ _ _ H)].
Qed.
Lemma gzi_bmap_old : forall (bl : list (N * (bptr * Z))) (LBL : list block) (bi : N) (e : bptr * Z) (k : block) (x : N),
  x <> bi -> LibBlkMap.bmap ((bi, e) :: bl) (k :: LBL) x = LibBlkMap.bmap bl LBL x.
Proof. intros bl LBL bi e k x NE. cbn [LibBlkMap.bmap]. destruct (N.eqb_spec bi x) as [E|_]; [congruence| reflexivity]. Qed.
Lemma gzi_bmap_new : forall (bl : list (N * (bptr * Z))) (LBL : list block) (bi : N) (e : bptr * Z) (k : block),
  LibBlkMap.bmap ((bi, e) :: bl) (k :: LBL) bi = Some k.
Proof. intros bl LBL bi e k. cbn [LibBlkMap.bmap]. rewrite N.eqb_refl. reflexivity. Qed.

 
Lemma gzi_ranges_set : forall (g : gzst) (v : Z) (s : list Z) (q : gzptr) (b : N),
  gz_ranges g -> 0 <= v < 2 ^ 32 -> Forall (fun c => 0 <= c < 256) s ->
  gz_ranges (gz_set_size v (gz_set_next_in q (gz_set_in (Some (b, s)) g))).
Proof.
  intros g v s q b R HV HS.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                 & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & PB).
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj HV (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
           (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20 (conj R21
           (conj (conj B1 (conj B2 (conj HS B4))) PB)))))))))))))))))))))).
Qed.

 
Lemma gzi_cb00 : forall (m : mem) (A : Z) (c : cell),
  rw_cells psegsS m A [c] -> rw_cells psegsS m A [CB 0 []; CB 0 []; c].
Proof.
  intros m A c H. pose proof H as (_ & H0 & H1 & _).
  apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc.Malloc_ifaceP.rw_cells_app psegsS m A [CB 0 []; CB 0 []] [c])).
  split.
  - split; [split|].
    + cbn. repeat split.
    + split; [lia| split; [cbn; lia| intros i Hi; exfalso; cbn in Hi; lia]].
    + split; [lia| split; [cbn; lia| intros i Hi; exfalso; cbn in Hi; lia]].
  - replace (A + Z.of_nat (cells_size [CB 0 []; CB 0 []])) with A by (cbn; lia). exact H.
Qed.

 
Lemma gzi_upd3 : forall (m m' : mem) (A : Z) (P0 P1 P2 P3 : list cell) (c1 c1' c2 c2' c3 c3' : cell)
  (o1 n1 o2 n2 o3 n3 e : Z),
  rw_cells psegsS m A (P0 ++ c1 :: P1 ++ c2 :: P2 ++ c3 :: P3) -> Frame.wmono psegsS m m' ->
  Z.of_nat (cells_size P0) = o1 -> Z.of_nat (csize c1) = n1 -> csize c1' = csize c1 ->
  o1 + n1 + Z.of_nat (cells_size P1) = o2 -> Z.of_nat (csize c2) = n2 -> csize c2' = csize c2 ->
  o2 + n2 + Z.of_nat (cells_size P2) = o3 -> Z.of_nat (csize c3) = n3 -> csize c3' = csize c3 ->
  o3 + n3 + Z.of_nat (cells_size P3) = e ->
  (forall a, A <= a < A + e -> ~ (A + o1 <= a < A + o1 + n1) -> ~ (A + o2 <= a < A + o2 + n2) ->
     ~ (A + o3 <= a < A + o3 + n3) -> m' (Mem.wa a) = m (Mem.wa a)) ->
  rw_cells psegsS m' (A + o1) [c1'] -> rw_cells psegsS m' (A + o2) [c2'] -> rw_cells psegsS m' (A + o3) [c3'] ->
  rw_cells psegsS m' A (P0 ++ c1' :: P1 ++ c2' :: P2 ++ c3' :: P3).
Proof.
  intros m m' A P0 P1 P2 P3 c1 c1' c2 c2' c3 c3' o1 n1 o2 n2 o3 n3 e H WM E1 N1 S1 E2 N2 S2 E3 N3 S3 EE AG H1 H2 H3.
  destruct (GK.gzk_cells_split psegsS m A P0 c1 _ H) as (Q0 & _ & R1).
  replace (A + Z.of_nat (cells_size P0) + Z.of_nat (csize c1)) with (A + o1 + n1) in R1 by lia.
  destruct (GK.gzk_cells_split psegsS m _ P1 c2 _ R1) as (Q1 & _ & R2).
  replace (A + o1 + n1 + Z.of_nat (cells_size P1) + Z.of_nat (csize c2)) with (A + o2 + n2) in R2 by lia.
  destruct (GK.gzk_cells_split psegsS m _ P2 c3 _ R2) as (Q2 & _ & Q3).
  replace (A + o2 + n2 + Z.of_nat (cells_size P2) + Z.of_nat (csize c3)) with (A + o3 + n3) in Q3 by lia.
  apply GK.gzk_cells_join.
  - apply (rw_cells_agree psegsS m m' A P0 Q0 WM). intros a Ha. apply AG; lia.
  - replace (A + Z.of_nat (cells_size P0)) with (A + o1) by lia. exact H1.
  - rewrite S1. replace (A + Z.of_nat (cells_size P0) + Z.of_nat (csize c1)) with (A + o1 + n1) by lia.
    apply GK.gzk_cells_join.
    + apply (rw_cells_agree psegsS m m' _ P1 Q1 WM). intros a Ha. apply AG; lia.
    + replace (A + o1 + n1 + Z.of_nat (cells_size P1)) with (A + o2) by lia. exact H2.
    + rewrite S2. replace (A + o1 + n1 + Z.of_nat (cells_size P1) + Z.of_nat (csize c2)) with (A + o2 + n2) by lia.
      apply GK.gzk_cells_join.
      * apply (rw_cells_agree psegsS m m' _ P2 Q2 WM). intros a Ha. apply AG; lia.
      * replace (A + o2 + n2 + Z.of_nat (cells_size P2)) with (A + o3) by lia. exact H3.
      * rewrite S3. replace (A + o2 + n2 + Z.of_nat (cells_size P2) + Z.of_nat (csize c3)) with (A + o3 + n3) by lia.
        apply (rw_cells_agree psegsS m m' _ P3 Q3 WM). intros a Ha. apply AG; lia.
Qed.



Lemma gzi_whandle_dir : forall (m2 m4 : mem) (d d1 : DS) (LBL : list block) (k : block) (p aa W : Z) (g : gzst)
  (bi : N) (fi : Z -> Z) (junk : list byte) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
  (pad1 pad2 zr1 zr2 : list byte),
  W = gz_want g -> gz_mode g = GZ_WRITE -> gz_have g = 0 -> GzWriteRun.gz_wokw g -> gz_size g = 0 -> gz_direct g <> 0 ->
  gz_in_heap (LibBlkMap.bmap (DState.d_blocks d) LBL) g LBL ->
  blk_is (LibBlkMap.bmap (DState.d_blocks d) LBL) (gz_self g) p 248 ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_ranges g ->
  gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 (LibBlkMap.bmap (DState.d_blocks d) LBL) p g pa ma ia oa ->
  gz_apart (LibBlkMap.bmap (DState.d_blocks d) LBL) g p ->
  rw_cells psegsS m2 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  Frame.wmono psegsS m2 m4 ->
  (forall a, p <= a < p + 248 -> ~ (p + 40 <= a < p + 44) -> ~ (p + 48 <= a < p + 56) -> ~ (p + 136 <= a < p + 144) ->
     m4 (Mem.wa a) = m2 (Mem.wa a)) ->
  rw_cells psegsS m4 (p + 40) [C4 (Z_to_bv 64 W)] -> rw_cells psegsS m4 (p + 48) [C8 (Z_to_bv 64 aa)] ->
  rw_cells psegsS m4 (p + 136) [C8 (Z_to_bv 64 0)] ->
  rw_cells psegsS m4 aa [CB (Z.to_nat (2 * W)) junk] ->
  DState.d_blocks d1 = (bi, (blk_id k, 2 * W)) :: DState.d_blocks d ->
  ~ In bi (map fst (DState.d_blocks d)) -> ~ In (blk_id k) (map blk_id LBL) ->
  blk_addr k = aa -> blk_size k = 2 * W -> (aa + 2 * W <= p \/ p + 248 <= aa) ->
  GW.gz_whandle psegsS LibBlkMap.bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC m4 d1 (k :: LBL) p
    (gz_set_size W (gz_set_next_in (GpAt 0) (gz_set_in (Some (bi, GzWrite_m.fresh_bytes fi (2 * W))) g))).
Proof.
  intros m2 m4 d d1 LBL k p aa W g bi fi junk pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
    EW HMD HHV WW HSZ D0 HHEAP HS L1 L2 L3 L4 HRG Hrest HAP Hc WM AG C40 C48 C136 CBK DB1 FR IDK EKA EKS KAP.
  subst W.
  pose proof WW as (WK & WX). pose proof WX as (XA & XB & XC).
  pose proof WK as (WMD & W2 & W8 & WDR & WSK & WAG & WRS & WFN & WZ0 & WZN).
  destruct (WZ0 HSZ) as (IN0 & OUT0 & STR0 & AV0).
  set (s := GzWrite_m.fresh_bytes fi (2 * gz_want g)).
  assert (LS : length s = Z.to_nat (2 * gz_want g)).
  { pose proof (GzWriteRunPf.zlen_fresh fi (2 * gz_want g) ltac:(lia)) as Z1. unfold GzWrite_m.zlen in Z1.
    fold s in Z1. lia. }
  assert (OLD : forall x k0, LibBlkMap.bmap (DState.d_blocks d) LBL x = Some k0 ->
                  LibBlkMap.bmap ((bi, (blk_id k, 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL) x = Some k0).
  { intros x k0 H. rewrite gzi_bmap_old; [exact H|]. intros ->. exact (FR (gzi_bmap_in _ _ _ _ H)). }
  assert (NBI : forall b, In b (gz_blks g) -> b <> bi).
  { intros b Hb ->. pose proof HHEAP as (_ & HIN & _). destruct (HIN bi Hb) as (k0 & Hk0 & _).
    exact (FR (gzi_bmap_in _ _ _ _ Hk0)). }
  assert (PERM : Permutation (gz_blks (gz_set_size (gz_want g) (gz_set_next_in (GpAt 0) (gz_set_in (Some (bi, s)) g))))
                   (bi :: gz_blks g)).
  { eapply Permutation_trans; [exact (GzWriteRunPf.blks_set_in g bi s IN0)|].
    apply Permutation_sym, Permutation_cons_append. }
  assert (PIN : forall x, In x (gz_blks (gz_set_size (gz_want g) (gz_set_next_in (GpAt 0) (gz_set_in (Some (bi, s)) g))))
                  -> In x (bi :: gz_blks g)) by (intros x Hx; eapply Permutation_in; [exact PERM| exact Hx]).
  unfold GW.gz_whandle. rewrite DB1.
  split; [exact HMD|]. split; [|split; [exact HHV| split]].
  -  
    exists pa, ma, aa, oa, nx, st0, jk, hw, ef, rs, fn, 0, no, ao, pad1, pad2, zr1, zr2.
    split.
    { destruct HS as (k0 & Hk0 & A0 & S0). exists k0. split; [exact (OLD _ _ Hk0)|]. split; [exact A0| exact S0]. }
    split.
    { set (Lc := gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
      assert (DZ : (gz_direct g =? 0) = false) by (apply Z.eqb_neq; exact D0).
      assert (EC : gz_cells (gz_set_size (gz_want g) (gz_set_next_in (GpAt 0) (gz_set_in (Some (bi, s)) g)))
                     pa ma aa oa nx st0 jk hw ef rs fn 0 no ao pad1 pad2 zr1 zr2
                   = firstn 7 Lc ++ C4 (Z_to_bv 64 (gz_want g)) :: firstn 1 (skipn 8 Lc) ++ C8 (Z_to_bv 64 aa)
                       :: firstn 16 (skipn 10 Lc) ++ C8 (Z_to_bv 64 0) :: skipn 27 Lc).
      { unfold Lc, gz_cells, gz_next_live, gz_bufs, gz_rd.
        cbn [firstn skipn app gz_set_size gz_set_next_in gz_set_in gz_self gz_have gz_next gz_pos gz_mode gz_fd
             gz_path_blk gz_path gz_size gz_want gz_in gz_out gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
             gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_msg gz_next_in gz_avail_in gz_next_out
             gz_avail_out gz_strm].
        rewrite HMD, HSZ, AV0, DZ, !andb_false_r. reflexivity. }
      rewrite EC.
      exact (gzi_upd3 m2 m4 p (firstn 7 Lc) (firstn 1 (skipn 8 Lc)) (firstn 16 (skipn 10 Lc)) (skipn 27 Lc)
               (nth 7 Lc (CB 0 [])) (C4 (Z_to_bv 64 (gz_want g))) (nth 9 Lc (CB 0 [])) (C8 (Z_to_bv 64 aa))
               (nth 26 Lc (CB 0 [])) (C8 (Z_to_bv 64 0)) 40 4 48 8 136 8 248 Hc WM
               eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
               (fun a Ha N1 N2 N3 => AG a Ha ltac:(clear - N1; lia) ltac:(clear - N2; lia) ltac:(clear - N3; lia))
               C40 C48 C136). }
    split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
    split.
    { exact (gzi_ranges_set g (gz_want g) s (GpAt 0) bi HRG
               ltac:(destruct HRG as (_ & _ & _ & _ & _ & R6 & _); exact R6) (GzWriteRunPf.byte_list_fresh fi _)). }
    split.
    {  
      destruct Hrest as (PB0 & PC & MO & _ & _).
      assert (BIS : forall b a n, blk_is (LibBlkMap.bmap (DState.d_blocks d) LBL) b a n ->
                      blk_is (LibBlkMap.bmap ((bi, (blk_id k, 2 * gz_want g)) :: DState.d_blocks d) (k :: LBL)) b a n).
      { intros b a n (k0 & Hk & Ha & Hn). exists k0. split; [exact (OLD _ _ Hk)|]. split; [exact Ha| exact Hn]. }
      split; [exact (BIS _ _ _ PB0)|]. split; [exact PC|].
      split.
      { unfold msg_ok in *. cbn [gz_msg gz_err gz_set_size gz_set_next_in gz_set_in].
        destruct (gz_msg g) as [|b0 s0] eqn:EMS; [exact MO|]. destruct MO as (E & BI & C).
        split; [exact E|]. split; [exact (BIS _ _ _ BI)| exact C]. }
      split.
      { intros _. split.
        - cbn [gz_in gz_in_live gz_next_in gz_avail_in gz_set_size gz_set_next_in gz_set_in fst snd]. unfold buf_ok.
          split.
          + exists k. split; [apply gzi_bmap_new|]. split; [exact EKA| rewrite EKS, LS; lia].
          + split; [lia|]. split; [lia|]. exists [], junk. rewrite LS.
            replace (Z.to_nat (2 * gz_want g) - Z.to_nat 0)%nat with (Z.to_nat (2 * gz_want g)) by (clear; lia).
            exact (gzi_cb00 m4 aa _ CBK).
        - cbn [gz_out gz_set_size gz_set_next_in gz_set_in]. rewrite OUT0. exact I. }
      unfold gz_strm_ok. cbn [gz_strm gz_set_size gz_set_next_in gz_set_in]. rewrite STR0. exact I. }
    split.
    { intros HB. exfalso. unfold gz_bufs in HB. cbn [gz_size gz_set_size] in HB.
      apply negb_false_iff, Z.eqb_eq in HB. lia. }
    split; [right; exact HMD|].
     
    intros b k' Hown Hk'.
    destruct (N.eqb_spec bi b) as [<-|NE].
    + rewrite gzi_bmap_new in Hk'. injection Hk' as Ek. subst k'. rewrite EKA, EKS. exact KAP.
    + rewrite gzi_bmap_old in Hk' by (intros E; apply NE; symmetry; exact E).
      assert (Ho : In b (gz_owned g)).
      { unfold gz_owned, gz_blks in Hown |- *.
        cbn [tl app gz_in gz_set_size gz_set_next_in gz_set_in gz_path_blk gz_self gz_out gz_msg gz_strm] in Hown.
        rewrite IN0. cbn [tl app].
        destruct Hown as [E|[E|Hown]]; [left; exact E| exfalso; exact (NE E)| right; exact Hown]. }
      exact (HAP b k' Ho Hk').
  -  
    split.
    + split; [|split].
      * unfold GzWrite_m.gz_wok. cbn -[GzWrite_m.zlen GzWrite_m.fresh_bytes GzWrite_m.byte_list].
        split; [exact WMD|]. split; [lia|]. split; [lia|]. split; [exact WDR|]. split; [exact WSK|].
        split; [exact WAG|]. split; [exact WRS|]. split; [exact WFN|].
        split; [intros H; lia|]. intros _. split; [reflexivity|].
        split; [exists bi, (GzWrite_m.fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                split; [apply GzWriteRunPf.zlen_fresh; lia | apply GzWriteRunPf.byte_list_fresh]|].
        split; [left; split; [exact AV0 | left; reflexivity]|].
        split; [intros _; split; [exact OUT0 | exact STR0]|]. intros H; lia.
      * exact XA.
      * split; [cbn; rewrite STR0; intros z ds H; discriminate H | exact XC].
    + intros _. exists bi, s, k. split; [reflexivity|]. split; [apply gzi_bmap_new| exact C136].
  -  
    pose proof HHEAP as (HND & HIN & HID).
    split; [|split].
    + apply (proj2 (stdpp.base.NoDup_ListNoDup _)).
      eapply Permutation_NoDup; [apply Permutation_sym; exact PERM|].
      constructor; [intros Hb; exact (NBI bi Hb eq_refl)| exact (proj1 (stdpp.base.NoDup_ListNoDup _) HND)].
    + intros b Hb. apply PIN in Hb. destruct Hb as [<-|Hb].
      * exists k. split; [apply gzi_bmap_new| left; reflexivity].
      * destruct (HIN b Hb) as (k0 & Hk0 & Ik0). exists k0. split; [exact (OLD _ _ Hk0)| right; exact Ik0].
    + intros b1 b2 k1 k2 Hb1 Hb2 Hk1 Hk2 Eid.
      apply PIN in Hb1. apply PIN in Hb2.
      destruct Hb1 as [<-|Hb1]; destruct Hb2 as [<-|Hb2].
      * reflexivity.
      * exfalso. rewrite gzi_bmap_new in Hk1. injection Hk1 as Ek. subst k1.
        rewrite gzi_bmap_old in Hk2 by exact (NBI b2 Hb2).
        destruct (HIN b2 Hb2) as (k0 & Hk0 & Ik0). rewrite Hk0 in Hk2. injection Hk2 as Ek. subst k2.
        apply IDK. rewrite Eid. apply in_map. exact Ik0.
      * exfalso. rewrite gzi_bmap_new in Hk2. injection Hk2 as Ek. subst k2.
        rewrite gzi_bmap_old in Hk1 by exact (NBI b1 Hb1).
        destruct (HIN b1 Hb1) as (k0 & Hk0 & Ik0). rewrite Hk0 in Hk1. injection Hk1 as Ek. subst k1.
        apply IDK. rewrite <- Eid. apply in_map. exact Ik0.
      * rewrite gzi_bmap_old in Hk1 by exact (NBI b1 Hb1). rewrite gzi_bmap_old in Hk2 by exact (NBI b2 Hb2).
        exact (HID b1 b2 k1 k2 Hb1 Hb2 Hk1 Hk2 Eid).
Qed.

 
Lemma gzi_le8_of_bytes : forall bs : list byte, length bs = 8%nat -> Mem.le8 (le_bytes_to_word bs) = bs.
Proof.
  intros bs HL. unfold Mem.le8, word_to_le_bytes, le_bytes_to_word.
  pose proof (F_fmt_fp_lib.bytes_le_to_Z_range bs) as HR. rewrite HL in HR.
  change (2 ^ (8 * Z.of_nat 8))%Z with (2^64)%Z in HR.
  rewrite unsigned_lit by lia. rewrite <- HL. apply F_fmt_fp_lib.Z_to_le_bytes_to_Z.
Qed.

 
Lemma gzi_cb8_c8_in : forall (m : mem) A pre post bs, rw_cells psegsS m A (pre ++ CB 8 bs :: post) ->
  rw_cells psegsS m A (pre ++ C8 (le_bytes_to_word bs) :: post).
Proof.
  intros m A pre post bs [[Hwf Hb] Hw].
  apply cells_wf_app in Hwf. destruct Hwf as [H1 [H2 H3]]. cbn in H2.
  split; [split|].
  - apply cells_wf_app. split; [exact H1|]. split; [exact I | exact H3].
  - rewrite !cells_bytes_app in *. cbn [cells_bytes cbytes] in Hb |- *. rewrite gzi_le8_of_bytes by exact H2. exact Hb.
  - rewrite !cells_size_app in *. cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma gzi_same_bytes : forall (m : mem) A cs cs', cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  cells_size cs' = cells_size cs -> rw_cells psegsS m A cs -> rw_cells psegsS m A cs'.
Proof. intros m A cs cs' W B S [[_ Hb] Hw]. split; [split; [exact W| rewrite B; exact Hb]| rewrite S; exact Hw]. Qed.
