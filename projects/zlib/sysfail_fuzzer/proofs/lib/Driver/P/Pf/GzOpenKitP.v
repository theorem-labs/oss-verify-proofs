(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzOpenKitP to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_ca_sound/MrP0/S0TrTail.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzOpenM GzPathS GzMallocCalleeS GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCalleeFS GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzOpenSB TrampSysStmt SysCellsP GzDpostSeqP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzHeapRdLaws GzRpresFreshP GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2 snprintf_c_proof_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapSsp GzRheapApart GzCstoreP StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_snprintf3L ArgsOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_pieces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
Import ListNotations.
Open Scope Z_scope.

Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).

 
Lemma munch1w : forall (m m' : word -> option byte) l h (x : word), Frame.munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. Qed.
Lemma magree1 : forall (m m' : word -> option byte) l h,
  Frame.munch [(l, h)] m m' -> Frame.wmono psegsS m m' ->
  DrvAgree.magree psegsS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.



Lemma zseq : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
    (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev) (st : PState) Q1 Q ms,
  m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
  (forall l, m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
             = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall d1 s1' ms1, Q1 (a1, d1) s1' ms1 ->
     implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a1) d1) s1' Q ms1) ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
Proof.
  intros A B m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms H1 H2 H3 H4.
  exact (ZliftSKitP.zliftS_seq raw_malloc raw_free psegsS A B ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q1 Q ms
           H1 H2 H3 H4).
Qed.

 
Lemma m32_small : forall x, 0 <= x < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 x = x.
Proof.
  intros x Hx. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32.
  replace OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.ones32 with (Z.ones 32) by reflexivity.
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

 
Lemma run_malloc_deny : forall n (g : ZHooksS.zgS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (ZHooksS.gs_sched32 g)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (ZHooksS.gs_cfg g)) (ZHooksS.gs_tick g) = true ->
  ZHooksS.gh_malloc HK0 n g
  = Prog.MRet (None, ZHooksS.mkGS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (ZHooksS.gs_tick g + 1))
                       (ZHooksS.gs_sched32 g) (ZHooksS.gs_cfg g) (ZHooksS.gs_sys g) DslZlibS.ENOMEM
                       (ZHooksD.ZD (ZHooksS.gs_tick g) :: ZHooksS.gs_log g)).
Proof. intros n g H. cbn [ZHooksS.hooksS ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc. rewrite H. reflexivity. Qed.
Lemma run_malloc_ok : forall n (g : ZHooksS.zgS),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit (ZHooksS.gs_sched32 g)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext (ZHooksS.gs_cfg g)) (ZHooksS.gs_tick g) = false ->
  ZHooksS.gh_malloc HK0 n g
  = Prog.MRet (Some (Z.to_N (ZHooksS.gs_tick g), ZHooksD.G0 (ZHooksS.gs_tick g)),
               ZHooksS.mkGS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.m32 (ZHooksS.gs_tick g + 1))
                 (ZHooksS.gs_sched32 g) (ZHooksS.gs_cfg g) (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)
                 (ZHooksD.ZA (Z.to_N (ZHooksS.gs_tick g)) n :: ZHooksS.gs_log g)).
Proof. intros n g H. cbn [ZHooksS.hooksS ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc. rewrite H. reflexivity. Qed.



Lemma blk_lookup_cons_ne : forall {P} (x b : N) (e : P * Z) (l : list (N * (P * Z))), x <> b ->
  ZHooksD.blk_lookup x ((b, e) :: l) = ZHooksD.blk_lookup x l.
Proof. intros P x b e l H. cbn. destruct (N.eqb_spec b x); [congruence| reflexivity]. Qed.
Lemma blk_lookup_in : forall {P} (x : N) (l : list (N * (P * Z))) e, ZHooksD.blk_lookup x l = Some e -> In x (map fst l).
Proof.
  intros P x l. induction l as [|[b e'] l IH]; cbn; intros e H; [discriminate|].
  destruct (N.eqb_spec b x) as [E|E]; [left; exact E| right; exact (IH e H)].
Qed.
Lemma fresh_id : forall {P} (bl : list (N * (P * Z))) n x e, Forall (fun y => Z.of_N (fst y) < n) bl -> 0 <= n ->
  ZHooksD.blk_lookup x bl = Some e -> x <> Z.to_N n.
Proof.
  intros P bl n x e HF Hn HL Ex. apply blk_lookup_in in HL. apply in_map_iff in HL. destruct HL as ([y ey] & Ey & Hy).
  cbn in Ey. subst y. rewrite Forall_forall in HF. specialize (HF _ Hy). cbn in HF. subst x. rewrite Z2N.id in HF by lia. lia.
Qed.

 
Lemma nodup_app_r' : forall {A} (l l' : list A), List.NoDup (l ++ l') -> List.NoDup l'.
Proof. intros A l l' H. induction l as [|x l IH]; [exact H|]. inversion H; subst. apply IH. assumption. Qed.

 
Ltac pcv :=
  match goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?X) _ _ _ _) =>
    let v := eval vm_compute in X in change (Z_to_bv 64 X) with (Z_to_bv 64 v) end.

 
Lemma bv_ltu_lit : forall a x, 0 <= a < 2^64 -> bv_ltu (Z_to_bv 64 a) (Z_to_bv 64 x) = (a <? x mod 2^64).
Proof.
  intros a x Ha. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). rewrite (Z.mod_small a) by lia. reflexivity.
Qed.
 
Lemma bv_eqb_lits_ne : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 -> a <> b -> bv_eqb (Z_to_bv 64 a) (Z_to_bv 64 b) = false.
Proof.
  intros a b Ha Hb Hn. unfold bv_eqb. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). rewrite !Z.mod_small by lia. apply Z.eqb_neq. exact Hn.
Qed.
 
Ltac if_lit :=
  repeat match goal with
         | |- context [if true then ?x else ?y] => change (if true then x else y) with x
         | |- context [if false then ?x else ?y] => change (if false then x else y) with y
         end.



Ltac rpc :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
    let v := eval vm_compute in X in
    replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 v) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.



Definition jt_base : Z := AddrPS.f_gz_open - 71836.
Definition jt_byte (i : Z) : byte :=
  match seg_rom psegsS (wa (jt_base + i)) with Some b => b | None => Z_to_bv 8 0 end.
Definition jt_ro_at (i : nat) : bool :=
  match seg_rom psegsS (wa (jt_base + Z.of_nat i)) with
  | Some _ => Mem.ro_addr psegsS (wa (jt_base + Z.of_nat i))
  | None => false
  end.
Definition jt_bytes : list byte := map (fun i => jt_byte (Z.of_nat i)) (seq 0 312).

Lemma jt_chk : forallb jt_ro_at (seq 0 312) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma jt_ro_gen : forall n k, forallb jt_ro_at (seq k n) = true ->
  Mem.ro_bytes psegsS (jt_base + Z.of_nat k) (map (fun i => jt_byte (Z.of_nat i)) (seq k n)).
Proof.
  intros n. induction n as [|n IH]; intros k H; [exact I|].
  cbn [seq map forallb] in H |- *. apply andb_true_iff in H as [H1 H2]. split.
  - unfold Mem.ro_byte, jt_byte, jt_ro_at in *.
    destruct (seg_rom psegsS (wa (jt_base + Z.of_nat k))) eqn:E; [split; [reflexivity| exact H1]| discriminate].
  - replace (jt_base + Z.of_nat k + 1) with (jt_base + Z.of_nat (S k)) by lia. apply IH. exact H2.
Qed.

Lemma jt_ro : Mem.ro_bytes psegsS jt_base jt_bytes.
Proof. pose proof (jt_ro_gen 312 0 jt_chk) as H. rewrite Z.add_0_r in H. exact H. Qed.

 
Definition jt_tgt (c : Z) : Z :=
  bv_signed (bv_extract 0 32 (le_bytes_to_word (firstn 4 (skipn (Z.to_nat (4 * (c - 43))) jt_bytes)))) + jt_base.


Definition hoff (c : Z) : Z :=
  if c =? 43 then 604 else if c =? 70 then 260 else if c =? 71 then 336 else if c =? 78 then 292
  else if c =? 82 then 316 else if c =? 84 then 300 else if c =? 97 then 348 else if c =? 101 then 284
  else if c =? 102 then 308 else if c =? 104 then 276 else if c =? 114 then 324 else if c =? 119 then 360
  else if c =? 120 then 268 else 212.

Lemma jt_tgt_ok : forall c, 43 <= c <= 120 -> jt_tgt c = AddrPS.f_gz_open + hoff c.
Proof.
  intros c Hc.
  assert (H : forallb (fun i => jt_tgt (43 + Z.of_nat i) =? AddrPS.f_gz_open + hoff (43 + Z.of_nat i)) (seq 0 78) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat (c - 43)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. replace (43 + (c - 43)) with c in H by lia. apply Z.eqb_eq. exact H.
Qed.

 
Definition scan1 (c : Z) (g : gzmode) : option gzmode :=
  if (48 <=? c) && (c <=? 57) then Some (mkMode (gm_mode g) (c - 48) (gm_strategy g) (gm_direct g)
                                            (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 114 then Some (mkMode GZ_READ (gm_level g) (gm_strategy g) (gm_direct g)
                                (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 119 then Some (mkMode GZ_WRITE (gm_level g) (gm_strategy g) (gm_direct g)
                                (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 97 then Some (mkMode GZ_APPEND (gm_level g) (gm_strategy g) (gm_direct g)
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 43 then None
  else if c =? 101 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                                (gm_excl g) true (gm_nonblock g))
  else if c =? 120 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                                true (gm_cloexec g) (gm_nonblock g))
  else if c =? 102 then Some (mkMode (gm_mode g) (gm_level g) Z_FILTERED (gm_direct g)
                                (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 104 then Some (mkMode (gm_mode g) (gm_level g) Z_HUFFMAN_ONLY (gm_direct g)
                                (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 82 then Some (mkMode (gm_mode g) (gm_level g) Z_RLE (gm_direct g)
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 70 then Some (mkMode (gm_mode g) (gm_level g) Z_FIXED (gm_direct g)
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 71 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (-1)
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else if c =? 78 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g)
                               (gm_excl g) (gm_cloexec g) true)
  else if c =? 84 then Some (mkMode (gm_mode g) (gm_level g) (gm_strategy g) 1
                               (gm_excl g) (gm_cloexec g) (gm_nonblock g))
  else Some g.

Lemma gz_scan_cons : forall c r g,
  gz_scan (c :: r) g = match scan1 c g with Some g' => gz_scan r g' | None => None end.
Proof.
  intros c r g. cbn [gz_scan]. unfold scan1.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

 
Definition scan_ok (g : gzmode) : Prop :=
  (gm_mode g = 0 \/ gm_mode g = 7247 \/ gm_mode g = 31153 \/ gm_mode g = 1) /\
  (gm_direct g = 0 \/ gm_direct g = 1 \/ gm_direct g = -1) /\
  (gm_level g = -1 \/ 0 <= gm_level g <= 9) /\ (0 <= gm_strategy g <= 4).

Lemma scan_ok_init : scan_ok gm_init.
Proof.
  unfold scan_ok, gm_init. cbn [gm_mode gm_direct gm_level gm_strategy].
  unfold GZ_NONE, Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. lia.
Qed.

Lemma scan1_ok : forall c g g', scan_ok g -> scan1 c g = Some g' -> scan_ok g'.
Proof.
  intros c g g' Hg H. unfold scan1 in H.
  destruct ((48 <=? c) && (c <=? 57)) eqn:HC.
  { injection H as <-. apply andb_true_iff in HC. destruct HC as [H1 H2]. apply Z.leb_le in H1, H2.
    unfold scan_ok in *. cbn [gm_mode gm_direct gm_level gm_strategy]. lia. }
  repeat (destruct (c =? _); [first [discriminate H| injection H as <-; unfold scan_ok in *;
            cbn [gm_mode gm_direct gm_level gm_strategy];
            unfold GZ_READ, GZ_WRITE, GZ_APPEND, Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE, Z_FIXED; lia]|]).
  injection H as <-. exact Hg.
Qed.

Lemma scan_ok_scan : forall s g g', scan_ok g -> gz_scan s g = Some g' -> scan_ok g'.
Proof.
  induction s as [|c s IH]; intros g g' Hg H.
  - cbn [gz_scan] in H. injection H as <-. exact Hg.
  - rewrite gz_scan_cons in H. destruct (scan1 c g) as [g1|] eqn:E; [|discriminate H].
    exact (IH g1 g' (scan1_ok c g g1 Hg E) H).
Qed.

 
Definition gz_mode_fin (g : gzmode) : option gzmode :=
  if gm_mode g =? GZ_NONE then None
  else if gm_mode g =? GZ_READ then
    (if gm_direct g =? 1 then None
     else if gm_direct g =? 0 then Some (mkMode GZ_READ (gm_level g) (gm_strategy g) 1 (gm_excl g)
                                                (gm_cloexec g) (gm_nonblock g))
     else Some g)
  else if gm_direct g =? -1 then None
  else Some g.

Lemma gz_mode_of_fin : forall s, gz_mode_of s = match gz_scan s gm_init with None => None | Some g => gz_mode_fin g end.
Proof. intros s. reflexivity. Qed.

 
Definition gm_flags (g : gzmode) : Z :=
  Z.lor (if gm_cloexec g then O_CLOEXEC else 0) (if gm_nonblock g then O_NONBLOCK else 0).

 
Lemma flags_or_e : forall g, Z.lor (Z.land (gm_flags g) 18446744073709551615) 524288
  = gm_flags (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) true (gm_nonblock g)).
Proof. intros g. unfold gm_flags. cbn [gm_cloexec gm_nonblock]. destruct (gm_cloexec g), (gm_nonblock g); reflexivity. Qed.
Lemma flags_or_N : forall g, Z.lor (Z.land (gm_flags g) 18446744073709551615) 2048
  = gm_flags (mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g) true).
Proof. intros g. unfold gm_flags. cbn [gm_cloexec gm_nonblock]. destruct (gm_cloexec g), (gm_nonblock g); reflexivity. Qed.



Definition scells (g : gzmode) (j0 j1 j2 j3 j4 j5 j6 : list byte) : list cell :=
  [CB 24 j0; C4 (Z_to_bv 64 (gm_mode g)); CB 12 j1; C8 (Z_to_bv 64 35184372088832); CB 16 j2;
   C4 (Z_to_bv 64 (gm_direct g)); CB 28 j3; C4 (Z_to_bv 64 (gm_level g)); C4 (Z_to_bv 64 (gm_strategy g)); CB 16 j4;
   C4 (Z_to_bv 64 0); CB 4 j5; C8 (Z_to_bv 64 0); CB 112 j6].

 
Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; try discriminate; [reflexivity|].
  cbn in H. injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab| exact (IH l2 Hl)].
Qed.

 
Lemma rw_cells_rebytes : forall (m : word -> option byte) A cs cs',
  rw_cells psegsS m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells psegsS m A cs'.
Proof.
  intros m A cs cs' [[Hwf HB] HW] Hwf' HE HS. split; [split; [exact Hwf'| rewrite HE; exact HB]| rewrite HS; exact HW].
Qed.



Definition sregs (RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 : word) (p pa : Z) (g : gzmode) (T5 T6 : word)
  : bvmap 5 word :=
  Frame.mkR RA SPw GP TP (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) S0 (Z_to_bv 64 p) (Z_to_bv 64 pa)
    (Z_to_bv 64 (gm_direct g)) (Z_to_bv 64 1) (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 (Z.b2z (gm_excl g)))
    (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) (Z_to_bv 64 31153) S3 (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 2048)
    S6 S7 S8 S9 S10 S11 (Z_to_bv 64 jt_base) (Z_to_bv 64 7247) T5 T6.

 
Definition dregs (RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 : word) (p pa : Z) (g : gzmode) (A2 T5 T6 : word)
  : bvmap 5 word :=
  Frame.mkR RA SPw GP TP (Z_to_bv 64 3) (Z_to_bv 64 524288) (Z_to_bv 64 2) S0 (Z_to_bv 64 p) (Z_to_bv 64 pa)
    (Z_to_bv 64 (gm_direct g)) A2 (Z_to_bv 64 (gm_mode g)) (Z_to_bv 64 (Z.b2z (gm_excl g)))
    (Z_to_bv 64 9) (Z_to_bv 64 77) (Z_to_bv 64 4) (Z_to_bv 64 31153) S3 (Z_to_bv 64 (gm_flags g)) (Z_to_bv 64 2048)
    S6 S7 S8 S9 S10 S11 (Z_to_bv 64 jt_base) (Z_to_bv 64 7247) T5 T6.



Definition oflag_base (g : gzmode) : Z := if gm_excl g then 32961 else 32833.

 
Ltac br_lit :=
  match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
    let v := eval vm_compute in c in
    lazymatch v with
    | true => change c with true
    | false => change c with false
    end; if_lit
  end.
 
Ltac at_pc off :=
  match goal with |- evt _ _ (MS _ _ (Z_to_bv 64 ?x) _ _ _ _) =>
    let a := eval vm_compute in x in let b := eval vm_compute in (AddrPS.f_gz_open + off) in constr_eq a b end.
 
Ltac walk_until off1 off2 := repeat (first [at_pc off1; fail 1 | at_pc off2; fail 1 | br_lit | zstep]).



Definition lf_ok {A} (mm : GH -> ZIface.SM ZHooksS.zgS A) : Prop :=
  forall t sc cf sy e, exists a g, mm HK0 (ZHooksS.mkGS t sc cf sy e []) = Prog.MRet (a, g)
    /\ forall l, mm HK0 (ZHooksS.mkGS t sc cf sy e l)
                 = Prog.MRet (a, ZHooksS.mkGS (ZHooksS.gs_tick g) sc cf (ZHooksS.gs_sys g) (ZHooksS.gs_errno g)
                                   (ZHooksS.gs_log g ++ l)).

Lemma lf_ret : forall A (a : A), lf_ok (fun _ => ZIface.sret a).
Proof. intros A a t sc cf sy e. exists a, (ZHooksS.mkGS t sc cf sy e []). split; [reflexivity|]. intros l. reflexivity. Qed.
Lemma lf_malloc : forall n, lf_ok (fun hk => ZHooksS.gh_malloc hk n).
Proof.
  intros n t sc cf sy e. cbn [ZHooksS.hooksS ZHooksS.gh_malloc]. unfold ZHooksS.tramp_alloc. cbn.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.aef_bit sc
              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.sched_ext cf) t);
    (eexists _, _; split; [reflexivity| intros l; reflexivity]).
Qed.
Lemma lf_free : forall b, lf_ok (fun hk => ZHooksS.gh_free hk b).
Proof. intros b t sc cf sy e. eexists _, _. split; [reflexivity| intros l; reflexivity]. Qed.
Lemma lf_open : forall p fl md, lf_ok (fun hk => ZHooksS.gh_open hk p fl md).
Proof.
  intros p fl md t sc cf sy e. cbn [ZHooksS.hooksS ZHooksS.gh_open]. unfold ZHooksS.sys_step.
  cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  destruct (SysState.sys_open sy e fl) as [[r e'] s']. eexists _, _. split; [reflexivity| intros l; reflexivity].
Qed.
Lemma lf_lseek : forall fd off wh, lf_ok (fun hk => ZHooksS.gh_lseek hk fd off wh).
Proof.
  intros fd off wh t sc cf sy e. cbn [ZHooksS.hooksS ZHooksS.gh_lseek]. unfold ZHooksS.sys_step.
  cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  destruct (SysState.sys_lseek sy e fd off wh) as [[r e'] s']. eexists _, _. split; [reflexivity| intros l; reflexivity].
Qed.
Lemma lf_fcntl : forall fd c a, lf_ok (fun hk => ZHooksS.gh_fcntl hk fd c a).
Proof.
  intros fd c a t sc cf sy e. cbn [ZHooksS.hooksS ZHooksS.gh_fcntl]. unfold ZHooksS.sys_step.
  cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
  destruct (SysState.sys_fcntl sy e fd c a) as [[r e'] s']. eexists _, _. split; [reflexivity| intros l; reflexivity].
Qed.
Lemma lf_bind : forall A B (mm : GH -> ZIface.SM ZHooksS.zgS A) (k : A -> GH -> ZIface.SM ZHooksS.zgS B),
  lf_ok mm -> (forall a, lf_ok (k a)) -> lf_ok (fun hk => ZIface.sbind (mm hk) (fun a => k a hk)).
Proof.
  intros A B mm k Hm Hk t sc cf sy e. destruct (Hm t sc cf sy e) as (a1 & g1 & _ & L1).
  destruct (Hk a1 (ZHooksS.gs_tick g1) sc cf (ZHooksS.gs_sys g1) (ZHooksS.gs_errno g1)) as (a2 & g2 & R2 & L2).
  exists a2, (ZHooksS.mkGS (ZHooksS.gs_tick g2) sc cf (ZHooksS.gs_sys g2) (ZHooksS.gs_errno g2)
                (ZHooksS.gs_log g2 ++ ZHooksS.gs_log g1)).
  unfold ZIface.sbind. split.
  - rewrite (L1 []). cbn [Prog.mbind fst snd]. rewrite app_nil_r. rewrite (L2 (ZHooksS.gs_log g1)). reflexivity.
  - intros l. rewrite (L1 l). cbn [Prog.mbind fst snd]. rewrite (L2 (ZHooksS.gs_log g1 ++ l)). cbn [ZHooksS.gs_tick
      ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log]. rewrite app_assoc. reflexivity.
Qed.

 
Ltac lf_auto :=
  repeat first
    [ apply lf_ret
    | apply lf_malloc | apply lf_free | apply lf_open | apply lf_lseek | apply lf_fcntl
    | apply lf_bind
    | match goal with |- forall _, _ => intros ? end
    | match goal with |- lf_ok _ => progress (cbv beta iota) end
    | match goal with |- lf_ok (fun _ => if ?c then _ else _) => destruct c end
    | match goal with |- lf_ok (fun _ => match ?x with _ => _ end) => destruct x end
    | progress unfold GzOpenM.gz_open_tail, GzOpenM.gz_fd_flags ].

 
Lemma lf_k1 : forall (path : list Z) (fd : Z) (mode : list Z) (r : option (Prog.blk * (Z -> Z))),
  lf_ok (fun hk : GH => match r with
                        | None => ZIface.sret None
                        | Some (self, _) =>
                            match gz_mode_of mode with
                            | None => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)
                            | Some gm =>
                                ZIface.sbind (ZHooksS.gh_malloc hk (Z.of_nat (length path) + 1)) (fun r2 =>
                                match r2 with
                                | None => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)
                                | Some (pblk, _) =>
                                    if fd =? -1
                                    then ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                           if fd' =? -1
                                           then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                                  ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                                           else GzOpenM.gz_open_tail hk self pblk path gm fd')
                                    else ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                                           (fun _ => GzOpenM.gz_open_tail hk self pblk path gm fd)
                                end)
                            end
                        end).
Proof. intros path fd mode r. destruct r as [[self g]|]; lf_auto. Qed.

 
Lemma lf_k2 : forall (path : list Z) (fd : Z) (self : N) (gm : gzmode) (r2 : option (Prog.blk * (Z -> Z))),
  lf_ok (fun hk : GH => match r2 with
                        | None => ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None)
                        | Some (pblk, _) =>
                            if fd =? -1
                            then ZIface.sbind (ZHooksS.gh_open hk path (gz_oflag gm) GZ_OPEN_PERM) (fun fd' =>
                                   if fd' =? -1
                                   then ZIface.sbind (ZHooksS.gh_free hk pblk) (fun _ =>
                                          ZIface.sbind (ZHooksS.gh_free hk self) (fun _ => ZIface.sret None))
                                   else GzOpenM.gz_open_tail hk self pblk path gm fd')
                            else ZIface.sbind (GzOpenM.gz_fd_flags hk gm fd)
                                   (fun _ => GzOpenM.gz_open_tail hk self pblk path gm fd)
                        end).
Proof. intros path fd self gm r2. destruct r2 as [[pblk g]|]; lf_auto. Qed.

 
Ltac lf_from H :=
  let l := fresh "l" in intros l;
  match goal with |- context [ZHooksS.mkGS ?t ?sc ?cf ?sy ?e l] =>
    let a := fresh "a" in let g := fresh "g" in let L := fresh "L" in
    destruct (H t sc cf sy e) as (a & g & _ & L); exact (L l) end.

 
Lemma pad8_le : forall x e s, x <= e -> x + s = e + (- e) mod 8 -> (- x) mod 8 <= s.
Proof. intros x e s H1 H2. Z.div_mod_to_equations. lia. Qed.

 
Lemma ivl_apart : forall a n b k, 0 < n -> 0 < k -> (forall x, a <= x < a + n -> ~ (b <= x < b + k)) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k Hn Hk H. destruct (Z_le_dec (a + n) b) as [H1|H1]; [left; exact H1|].
  destruct (Z_le_dec (b + k) a) as [H2|H2]; [right; exact H2|]. exfalso. apply (H (Z.max a b)); lia.
Qed.

 
Lemma ceil8_le : forall e k, e <= k -> k mod 16 = 0 -> e + (- e) mod 8 <= k.
Proof. intros e k H1 H2. Z.div_mod_to_equations. lia. Qed.

 
Definition img_byte (a : Z) : byte := match seg_rom psegsS (wa a) with Some b => b | None => Z_to_bv 8 0 end.
Definition img_ro_at (a : Z) : bool :=
  match seg_rom psegsS (wa a) with Some _ => Mem.ro_addr psegsS (wa a) | None => false end.
Lemma img_ro_gen : forall a n k, forallb (fun i => img_ro_at (a + Z.of_nat i)) (seq k n) = true ->
  Mem.ro_bytes psegsS (a + Z.of_nat k) (map (fun i => img_byte (a + Z.of_nat i)) (seq k n)).
Proof.
  intros a n. induction n as [|n IH]; intros k H; [exact I|].
  cbn [seq map forallb] in H |- *. apply andb_true_iff in H as [H1 H2]. split.
  - unfold Mem.ro_byte, img_byte, img_ro_at in *.
    destruct (seg_rom psegsS (wa (a + Z.of_nat k))) eqn:E; [split; [reflexivity| exact H1]| discriminate].
  - replace (a + Z.of_nat k + 1) with (a + Z.of_nat (S k)) by lia. apply IH. exact H2.
Qed.

 
Definition fmt_addr : Z := AddrPS.f_gz_open - 80759.
Lemma fmt_ro : Mem.ro_bytes psegsS fmt_addr (F_fmt_fp_lib.zb [37; 115; 0]).
Proof.
  replace (F_fmt_fp_lib.zb [37; 115; 0]) with (map (fun i => img_byte (fmt_addr + Z.of_nat i)) (seq 0 3))
    by (apply bytes_eq_unsigned; vm_compute; reflexivity).
  pose proof (img_ro_gen fmt_addr 3 0 ltac:(vm_compute; reflexivity)) as H. rewrite Z.add_0_r in H. exact H.
Qed.

 
Lemma printf_pieces_s1 : forall s, Prelim.zlength s < FmtFp.INT_MAX - 256 ->
  Printf_model.printf_pieces [37; 115; 0] [Printf_model.PA_s s] = Some ([[]; []; s], Prelim.zlength s).
Proof.
  intros s Hs. pose proof (Printf_pieces.zlength_nonneg' s) as H0. unfold Printf_model.printf_pieces.
  change (length [37; 115; 0]) with 3%nat.
  rewrite Printf_pieces.ppl_unfold.
  match goal with |- ?l = _ =>
    let l' := eval cbv -[Printf_model.printf_pieces_loop Printf_model.conv_pieces] in l in change l with l' end.
  rewrite Printf_pieces.conv_pieces_s by lia.
  rewrite Printf_pieces.ppl_unfold. cbn. rewrite Z.add_0_l. reflexivity.
Qed.



Definition dsys (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (s : SysState.sysS) (e : Z)
  : DState.dstate bptr DslZlibS.zt DslZlibS.zobj :=
  ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s e []) d.



Lemma sys_fcntl_wrap : forall s e fd cmd arg,
  match SysState.sys_fcntl s (bv_unsigned (Z_to_bv 64 e)) fd cmd arg, SysState.sys_fcntl s e fd cmd arg with
  | (r1, e1, s1), (r0, e0, s0) => r1 = r0 /\ s1 = s0 /\ Z_to_bv 64 e1 = Z_to_bv 64 e0
  end.
Proof.
  intros s e fd cmd arg. unfold SysState.sys_fcntl. destruct (SysState.tick s SysState.K_FCNTL) as [x s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| repeat split].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    repeat split; apply Z_to_bv_bv_unsigned.
Qed.
Lemma sys_lseek_wrap : forall s e fd off wh,
  match SysState.sys_lseek s (bv_unsigned (Z_to_bv 64 e)) fd off wh, SysState.sys_lseek s e fd off wh with
  | (r1, e1, s1), (r0, e0, s0) => r1 = r0 /\ s1 = s0 /\ Z_to_bv 64 e1 = Z_to_bv 64 e0
  end.
Proof.
  intros s e fd off wh. unfold SysState.sys_lseek. destruct (SysState.tick s SysState.K_LSEEK) as [x s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| repeat split].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; try (repeat split; fail);
    repeat match goal with |- context [match ?b with _ => _ end] => destruct b end;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    repeat split; try apply Z_to_bv_bv_unsigned.
Qed.
Lemma sys_open_wrap : forall s e flags,
  match SysState.sys_open s (bv_unsigned (Z_to_bv 64 e)) flags, SysState.sys_open s e flags with
  | (r1, e1, s1), (r0, e0, s0) => r1 = r0 /\ s1 = s0 /\ Z_to_bv 64 e1 = Z_to_bv 64 e0
  end.
Proof.
  intros s e flags. unfold SysState.sys_open. destruct (SysState.tick s SysState.K_OPEN) as [x s0].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; try (repeat split; fail).
  destruct (SysState.open_commit s0 flags) as [fd s1]. repeat split. apply Z_to_bv_bv_unsigned.
Qed.

 
Lemma zbytes_nonul : forall s : list Z, Forall (fun c => 0 < c < 256) s -> ~ In (Z_to_bv 8 0) (zbytes s).
Proof.
  intros s HF Hin. unfold zbytes in Hin. apply in_map_iff in Hin. destruct Hin as (c & Ec & Hc).
  rewrite Forall_forall in HF. specialize (HF c Hc).
  apply (f_equal bv_unsigned) in Ec. rewrite !Z_to_bv_unsigned in Ec. unfold bv_wrap in Ec.
  change (bv_modulus 8) with 256 in Ec. rewrite Z.mod_small in Ec by lia. rewrite Zmod_0_l in Ec. lia.
Qed.

Section GzOpenKitP.
  Context {rc : runConstT}.
   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZOPEN_STACK_S : Z.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
   
  Hypothesis BMAP_IN0 : GzCallP.BMAP_IN bmapS.
   
  Hypothesis GZ_RHEAP_POS0 : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_AL16 : GzHeapRdLaws.GZ_RHEAP_AL16 RHEAP.
  

  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  

  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.
   
  Hypothesis GZ_RHEAP_TLS0 : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  

  Hypothesis GZ_BMAP_KEEP0 : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_HEAD0 : GzBmapHead.GZ_BMAP_HEAD bmapS.
  

  Hypothesis GZ_RCLIENT_BLK0 : GzCstoreP.GZ_RCLIENT_BLK rclientS.
   
  Variables (TMALLOC_STACK_S FREE_STACK_S : Z).
  Hypothesis HDM : 0 <= TMALLOC_STACK_S /\ TMALLOC_STACK_S + 80 <= GZOPEN_STACK_S.
  Hypothesis HDF : 0 <= FREE_STACK_S /\ FREE_STACK_S + 80 <= GZOPEN_STACK_S.
  Hypothesis HMALLOC : @GzCalleeFS.malloc_spec_zS_stmtF rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S AddrPS.f_tramp_malloc TMALLOC_STACK_S.
  Hypothesis HFREE : @GzCalleeFS.free_spec_zS_stmtF rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS AddrPS.f_free FREE_STACK_S.
  

  Hypothesis HSTRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis GZ_RD8 : GzHeapRdLaws.GZ_RHEAP_RD_UPTO8 psegsS RHEAP.
  Hypothesis GZ_RHEAP_SSP0 : GzRheapSsp.GZ_RHEAP_SSP RHEAP.
  Hypothesis GZ_RHEAP_IMG0 : GzRheapApart.GZ_RHEAP_IMG AddrPS.img_lo AddrPS.img_hi RHEAP.
  Hypothesis HDSNP : 80 + snprintf_c_proof_r2.SNP_DEPTH <= GZOPEN_STACK_S.
   
  Hypothesis HOPEN : TrampSysStmt.tramp_sys_open_stmt psegsS SYS_B AddrPS.f_tramp_sys_open.
  Hypothesis HFCNTL : TrampSysStmt.tramp_sys_fcntl_stmt psegsS SYS_B AddrPS.f_tramp_sys_fcntl.
  Hypothesis HLSEEK : TrampSysStmt.tramp_sys_lseek_stmt psegsS SYS_B AddrPS.f_tramp_sys_lseek.
  Hypothesis GZ_RHEAP_TSYS0 : GzCallP.GZ_RHEAP_TSYS psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS0 : GzCallP.GZ_RAUXV_TSYS psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_SCHED_APART_TSYS0 : GzCallP.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE0 : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW0 : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).


  Lemma TLSB : forall i, 0 <= i < 8 -> bv_unsigned (Z_to_bv 64 RATPS) - 48 + i < ATOP.
  Proof using All. intros i Hi. unfold GzCallP.GZ_TLS_BELOW in TLSB0. lia. Qed.

   
  Lemma cpre_lower : forall (D TICKS k D' TICKS' : Z) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z),
    0 <= k -> 0 <= D' -> D' + k <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    (forall x : word, (bv_unsigned x < bv_unsigned sp - k \/ bv_unsigned sp <= bv_unsigned x) -> m1 x = m x) ->
    DrvAgree.magree psegsS (fun a => a < bv_unsigned sp - k \/ bv_unsigned sp <= a) m m1 ->
    Frame.wmono psegsS m m1 -> mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp - k) ->
    (bv_unsigned sp - k) mod 16 = 0 -> bv_unsigned ra2 mod 2 = 0 ->
    cpre D' TICKS' m1 st d LB LBL ra2 (Z_to_bv 64 (bv_unsigned sp - k)) tp fc lo B.
  Proof using All.
    intros D TICKS k D' TICKS' m m1 st d LB LBL ra ra2 sp tp fc lo B Hk HD' HDk HT Hpre Uq MA WM MI1 ST1 S16 RA2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPe & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (HA0 : 0 <= ATOP) by (pose proof (@ATOP_lo rc); lia).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - k)) = bv_unsigned sp - k) by (rewrite unsigned_lit by lia; reflexivity).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre. rewrite USP.
    split; [split|].
    - apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m1 HR WM). intros x Hx. apply Uq. lia.
    - split; [exact HL|]. split; [exact HND|].
      split; [apply (GZ_RAUXV_FRAME m m1 B HAUX WM); intros x Hx; apply Uq; lia|].
      split; [lia|].
      split.
      { unfold TrampSysStmt.sys_pre. rewrite USP.
        split; [apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m m1 _ MA); [| exact HSYS];
                intros a Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; lia|].
        split; [exact ST1|]. split; [lia|]. split; [exact MI1|]. split; [lia| exact HTP]. }
      split.
      { unfold TrampSysStmt.errno_pre. rewrite USP.
        split; [apply (DrvAgree.rw_cells_magree psegsS _ m m1 _ _ MA HERR); cbn [cells_size csize]; intros a Ha; lia|].
        split; lia. }
      split; [apply (GZ_SCHED_FRAME m m1 d HSCH WM); intros x Hx; apply Uq; pose proof (GZ_SCHED_BELOW _ Hx); lia|].
      split; [exact HATOP| exact HBRK].
    - split; [exact HTPe|]. split; [exact S16|]. split; [exact RA2|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [apply (GZ_PRELRO_FRAME m m1 HPRL WM); intros x Hx; apply Uq; lia|].
      split.
      { destruct HLOC as (H48 & L & c & RL & RC & ROM). split; [exact H48|].
        destruct RC as (RCw & RC0 & RC8 & _).
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length [C8 c] RCw) in RC8.
        cbn [cells_size csize] in RC8.
        destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsS m1 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) ROM) as [c' RC'].
        exists L, c'. split; [| split; [exact RC'| exact ROM]].
        apply (GzDpostSeqP.gzpn_ro_cells_agree psegsS m m1 (bv_unsigned tp - 48) [C8 L] RL).
        intros i Hi. cbn [cells_size csize] in Hi. apply Uq.
        pose proof (TLSB (Z.of_nat i) ltac:(lia)) as TB. rewrite <- HTPe in TB.
        rewrite Mem.wa_unsigned by lia. lia. }
      split; [exact HS32|]. split; [exact HAN|]. split; [lia|]. split; [exact HCFG| exact HIDS].
  Qed.


   
  Lemma magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DrvAgree.magree psegsS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof using All. intros LB sp X m m' RP a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT LB sp X m m' a RP Ha Hc Hx). Qed.

   
  Lemma keep_frame : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys SYS_B sched_fp tp a) ->
    rw_cells psegsS m1 S cs -> rw_cells psegsS m2 S cs.
  Proof using All.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree psegsS _ m1 m2 S cs (magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply GZ_RCLIENT_ABOVE; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

   
  Lemma frame_not_xsys : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z), 80 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - 80 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys SYS_B sched_fp tp a.
  Proof using All.
    intros D TICKS m st d LB LBL ra sp tp fc lo B HD ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

   
  Lemma inv_init : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (m1 : mem),
    80 <= D -> cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    Frame.munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 -> Frame.wmono psegsS m m1 -> mem_inv psegsS m1 ->
    stk psegsS m1 lo (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun _ => False) lo m st d m1 LBL fc B.
  Proof using All.
    intros D TICKS m st d LB LBL ra sp tp fc lo B m1 HD PRE MU WM MI ST.
    exact (GzDpostSeqP.gz_call_post_frame psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
             D TICKS m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 80) m1 (fun _ => False) PRE ltac:(lia) MU WM MI ST).
  Qed.

   
  Lemma inv_extend : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (X1 Xk : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32),
    80 <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + 0 < 2^31 ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 80)) tp LB LBL1 Xk lo m1 st2 d2 m2 LBL2 fc2 B ->
    stk psegsS m2 (bv_unsigned sp - 80) (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun a => X1 a \/ Xk a) lo m st2 d2 m2 LBL2 fc2 B.
  Proof using All.
    intros D TICKS m st d LB LBL ra sp tp fc lo B X1 Xk st1 d1 m1 LBL1 fc1 st2 d2 m2 LBL2 fc2 HD PRE P1 X1B X1T S1 C1 A1 A1T P2 STK2.
    pose proof PRE as PRE'. destruct PRE' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) &
                                             (_ & _ & HRA & _ & _ & _ & _ & _ & _ & HAT & _ & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (GzDpostSeqP.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  D TICKS D 0 m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 A1 A1T) as PRE1.
    pose proof P2 as P2'. destruct P2' as ((MI2 & _) & _).
    pose proof (GzDpostSeqP.gz_call_post_seq psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS
                  GZ_RPRES_WEAKEN D m1 st1 d1 LB LBL1 sp (Z_to_bv 64 (bv_unsigned sp - 80)) tp lo B m1 m2 m2 Xk Xk st2 d2 LBL2
                  fc2 (proj1 PRE1) ltac:(rewrite USP; lia) (Frame.munch_refl _ _) (Frame.wmono_refl _ _) P2
                  (Frame.munch_refl _ _) (Frame.wmono_refl _ _) MI2 ltac:(rewrite USP; exact STK2) (fun a H => H)) as P2S.
    destruct P1 as (DP1 & _). destruct P2S as (DP2 & XP2).
    split; [| exact XP2].
    apply (GzDpostSeqP.gz_dpost_trans psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
             GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST sp tp LB LBL LBL1 LBL2 X1 Xk lo B m m1 m2 st1 st2 d1 d2 DP1 DP2).
    destruct DP1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1). exact KP1.
  Qed.

   
  Lemma cpost_weaken : forall (sp tp : word) (LB LBL : list block) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B -> (forall a, X a -> X' a) ->
    cpost sp tp LB LBL X' lo m st' d' m' LBL' fc' B.
  Proof using All.
    intros sp tp LB LBL X X' lo m st' d' m' LBL' fc' B ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP) XX.
    assert (RP' : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X' a \/ GzCallP.gz_xsys SYS_B sched_fp tp a) m m').
    { apply (GZ_RPRES_WEAKEN _ _ _ _ _ _ _ _ RP); [lia| intros b Hb; exact Hb|].
      intros a [H|H]; [left; exact (XX a H)| right; exact H]. }
    assert (LS' : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X' a)).
    { intros k Hk. destruct (LS k Hk) as [H|H]; [left; exact H| right; intros a Ha; exact (XX a (H a Ha))]. }
    exact (conj (conj MI (conj ST (conj RA (conj RH (conj LR (conj RP' (conj SC (conj EC (conj SR LS'))))))))) XP).
  Qed.



  Lemma cpost_hstore : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m1 : mem) (LBL' : list block) (fc' : bv 32) (B : Z) (m2 : mem) (W : Z -> Prop),
    cpost sp tp LB LBL X lo m st' d' m1 LBL' fc' B -> tp = Z_to_bv 64 RATPS -> ATOP <= lo -> ATOP <= B ->
    ATOP <= bv_unsigned sp ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    (forall a, W a -> GzCallP.gz_in_blks LBL' a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> m2 x = m1 x) ->
    Frame.wmono psegsS m1 m2 -> mem_inv psegsS m2 ->
    cpost sp tp LB LBL X lo m st' d' m2 LBL' fc' B.
  Proof using All.
    intros sp tp LB LBL X lo m st' d' m1 LBL' fc' B m2 W
      ((MI1 & STK1 & RX1 & RH1 & LR1 & RP1 & SC1 & EC1 & SR1 & KP1) & XP1) TP HAL HAB HAS BLW HW EQ WM MI2.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (WIN : forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL') a).
    { intros a Ha. destruct (proj1 (HW a Ha)) as (k & Hk & Hka). exists k. split; [apply in_or_app; right; exact Hk| exact Hka]. }
    assert (WAT : forall a, W a -> 0 <= a < ATOP).
    { intros a Ha. destruct (WIN a Ha) as (k & Hk & Hka). pose proof (GZ_RHEAP_BELOW _ _ _ _ RH1 Hk). lia. }
    assert (WXS : forall a, W a -> ~ GzCallP.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite TP. exact (GZ_HEAP_APART_XSYS _ _ _ a RH1 (WIN a Ha)). }
    assert (EQa : forall a, 0 <= a < 2^64 -> ~ W a -> m2 (Mem.wa a) = m1 (Mem.wa a)).
    { intros a Ha Hn. apply EQ. rewrite Mem.wa_unsigned by lia. exact Hn. }
    assert (MAG : DrvAgree.magree psegsS (fun a => ~ W a) m1 m2).
    { intros a Ha Hn. split; [exact (EQa a Ha Hn)| apply WM]. }
    destruct STK1 as (S0 & S1 & S2).
    split; [split|].
    - exact MI2.
    - split.
      { split; [exact S0|]. split; [exact S1|]. intros a Ha. destruct (S2 a Ha) as [Hw (b & Hb)].
        split; [apply WM; exact Hw|]. exists b. unfold mrd in *.
        rewrite (EQa a ltac:(lia)); [exact Hb| intros HWa; pose proof (WAT a HWa); lia]. }
      split.
      { apply (GZ_RAUXV_HSTORE st' (LB ++ LBL') m1 m2 B RX1 RH1 WM). intros x [[Hx Hnb]|Hx]; apply EQ.
        - intros HWa. exact (Hnb (WIN _ HWa)).
        - intros HWa. pose proof (WAT _ HWa). lia. }
      split.
      { apply (GZ_RHEAP_HSTORE st' (LB ++ LBL') m1 m2 RH1 WM). intros x _ Hnb. apply EQ. intros HWa. exact (Hnb (WIN _ HWa)). }
      split; [exact LR1|].
      split.
      { apply (GZ_RPRES_TRANS _ _ _ m m1 m2 RP1).
        apply (GZ_RPRES_RESTRICT _ _ W).
        - apply (GZ_RPRES_X (LB ++ LBL) lo (bv_unsigned sp) W m1 m2); [| exact BLW| exact WM|].
          + exact HAL.
          + intros x _ Hx. exact (EQ x Hx).
        - intros a HWa Hc. exfalso. destruct (HW a HWa) as [Hin Hnin].
          refine (GZ_RCLIENT_FRESH st' (LB ++ LBL) (LB ++ LBL') m1 (bv_unsigned sp) a RH1 (WIN a HWa) Hnin _ Hc).
          pose proof (WAT a HWa). lia. }
      split.
      { apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m1 m2 _ MAG); [| exact SC1].
        intros a Ha HWa. apply (WXS a HWa). unfold GzCallP.gz_xsys. left. exact Ha. }
      split.
      { apply (DrvAgree.rw_cells_magree psegsS _ m1 m2 _ _ MAG EC1).
        intros a Ha HWa. cbn [cells_size csize] in Ha. apply (WXS a HWa). unfold GzCallP.gz_xsys. right. left. lia. }
      split.
      { apply (GZ_SCHED_FRAME m1 m2 d' SR1 WM). intros x Hx. apply EQ. intros HWa.
        apply (WXS _ HWa). unfold GzCallP.gz_xsys. right. right. exact Hx. }
      exact KP1.
    - exact XP1.
  Qed.

  

  Lemma cpost_hstore2 : forall (D TICKS : Z) (mE : mem) (stE : PState) (dE : DS) (raE : word) (fcE : bv 32)
      (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m1 : mem) (LBL' : list block) (fc' : bv 32) (B : Z) (m2 : mem) (W : Z -> Prop),
    0 <= D -> cpre D TICKS mE stE dE LB LBL raE sp tp fcE lo B ->
    cpost sp tp LB LBL X lo m st' d' m1 LBL' fc' B ->
    (forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP) ->
    (forall a, W a -> GzCallP.gz_in_blks LBL' a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    (forall x : word, ~ W (bv_unsigned x) -> ~ (bv_unsigned sp - D <= bv_unsigned x < bv_unsigned sp) -> m2 x = m1 x) ->
    Frame.wmono psegsS m1 m2 -> mem_inv psegsS m2 -> stk psegsS m2 lo (bv_unsigned sp) ->
    cpost sp tp LB LBL X lo m st' d' m2 LBL' fc' B.
  Proof using All.
    intros D TICKS mE stE dE raE fcE sp tp LB LBL X lo m st' d' m1 LBL' fc' B m2 W HD0 PRE
      ((MI1 & STK1 & RX1 & RH1 & LR1 & RP1 & SC1 & EC1 & SR1 & KP1) & XP1) BLW HW EQ WM MI2 STK2.
    pose proof PRE as PRE'.
    destruct PRE' as ((_ & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & (TP & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (WIN : forall a, W a -> GzCallP.gz_in_blks (LB ++ LBL') a).
    { intros a Ha. destruct (proj1 (HW a Ha)) as (k & Hk & Hka). exists k. split; [apply in_or_app; right; exact Hk| exact Hka]. }
    assert (WAT : forall a, W a -> 0 <= a < ATOP).
    { intros a Ha. destruct (WIN a Ha) as (k & Hk & Hka). pose proof (GZ_RHEAP_BELOW _ _ _ _ RH1 Hk). lia. }
    assert (WXS : forall a, W a -> ~ GzCallP.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite TP. exact (GZ_HEAP_APART_XSYS _ _ _ a RH1 (WIN a Ha)). }
    assert (EQa : forall a, 0 <= a < 2^64 -> ~ W a -> ~ (bv_unsigned sp - D <= a < bv_unsigned sp) -> m2 (Mem.wa a) = m1 (Mem.wa a)).
    { intros a Ha Hn Hs. apply EQ; rewrite Mem.wa_unsigned by lia; assumption. }
    assert (MAG : DrvAgree.magree psegsS (fun a => ~ W a /\ ~ (bv_unsigned sp - D <= a < bv_unsigned sp)) m1 m2).
    { intros a Ha [Hn Hs]. split; [exact (EQa a Ha Hn Hs)| apply WM]. }
    split; [split|].
    - exact MI2.
    - split; [exact STK2|].
      split.
      { apply (GZ_RAUXV_HSTORE st' (LB ++ LBL') m1 m2 B RX1 RH1 WM). intros x [[Hx Hnb]|Hx]; apply EQ.
        - intros HWa. exact (Hnb (WIN _ HWa)).
        - lia.
        - intros HWa. pose proof (WAT _ HWa). lia.
        - lia. }
      split.
      { apply (GZ_RHEAP_HSTORE st' (LB ++ LBL') m1 m2 RH1 WM). intros x Hx Hnb. apply EQ.
        - intros HWa. exact (Hnb (WIN _ HWa)).
        - lia. }
      split; [exact LR1|].
      split.
      { apply (GZ_RPRES_TRANS _ _ _ m m1 m2 RP1).
        apply (GZ_RPRES_RESTRICT _ _ W).
        - apply (GZ_RPRES_X (LB ++ LBL) (bv_unsigned sp - D) (bv_unsigned sp) W m1 m2); [lia| exact BLW| exact WM|].
          intros x H1 H2. exact (EQ x H2 H1).
        - intros a HWa Hc. exfalso. destruct (HW a HWa) as [Hin Hnin].
          refine (GZ_RCLIENT_FRESH st' (LB ++ LBL) (LB ++ LBL') m1 (bv_unsigned sp) a RH1 (WIN a HWa) Hnin _ Hc).
          pose proof (WAT a HWa). lia. }
      split.
      { apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m1 m2 _ MAG); [| exact SC1].
        intros a Ha. split.
        - intros HWa. apply (WXS a HWa). unfold GzCallP.gz_xsys. left. exact Ha.
        - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia. }
      split.
      { apply (DrvAgree.rw_cells_magree psegsS _ m1 m2 _ _ MAG EC1).
        intros a Ha. cbn [cells_size csize] in Ha. split.
        - intros HWa. apply (WXS a HWa). unfold GzCallP.gz_xsys. right. left. lia.
        - lia. }
      split.
      { apply (GZ_SCHED_FRAME m1 m2 d' SR1 WM). intros x Hx. apply EQ.
        - intros HWa. apply (WXS _ HWa). unfold GzCallP.gz_xsys. right. right. exact Hx.
        - pose proof (GZ_SCHED_BELOW _ Hx). lia. }
      exact KP1.
    - exact XP1.
  Qed.

   
  Lemma cpost_fc : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' fc'' : bv 32) (B : Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B -> frm0 fc'' -> cpost sp tp LB LBL X lo m st' d' m' LBL' fc'' B.
  Proof using All.
    intros sp tp LB LBL X lo m st' d' m' LBL' fc' fc'' B (DP & (_ & BRK) & ND & IDS) FR.
    exact (conj DP (conj (conj FR BRK) (conj ND IDS))).
  Qed.


   
  Lemma fresh_apart : forall (st : PState) (LB LBL : list block) (mm : mem) (k : block) (a : Z),
    RHEAP st (LB ++ k :: LBL) mm -> blk_addr k <= a < blk_addr k + blk_size k ->
    GzCallP.gz_in_blks (k :: LBL) a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a.
  Proof using All.
    intros st LB LBL mm k a RH Ha. split; [exists k; split; [left; reflexivity| exact Ha]|].
    intros (k' & Hk' & Ha').
    pose proof (GZ_RHEAP_NODUP _ _ _ RH) as ND. rewrite map_app in ND. cbn [map] in ND.
    apply NoDup_remove_2 in ND. rewrite <- map_app in ND.
    assert (NE : blk_id k' <> blk_id k) by (intros E; apply ND; rewrite <- E; apply in_map; exact Hk').
    assert (I' : In k' (LB ++ k :: LBL)).
    { apply in_app_or in Hk'. apply in_or_app. destruct Hk' as [H|H]; [left; exact H| right; right; exact H]. }
    assert (Ik : In k (LB ++ k :: LBL)) by (apply in_or_app; right; left; reflexivity).
    destruct (GZ_RHEAP_DISJ _ _ _ k' k RH I' Ik NE); lia.
  Qed.

   
  Lemma kept_bytes : forall (sp tp : word) (LB LBL : list block) (X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B a : Z) (s : list Z),
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    (forall x, a <= x < a + Z.of_nat (length s) + 1 -> ~ X x) ->
    GzOpenS.kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp a s ->
    bytes_at psegsS m a (zbytes (s ++ [0])) -> bytes_at psegsS m' a (zbytes (s ++ [0])).
  Proof using All.
    intros sp tp LB LBL X lo m st' d' m' LBL' fc' B a s ((_ & _ & _ & _ & _ & RP & _) & _) NX KP (H0 & H1 & HB).
    assert (LEN : length (zbytes (s ++ [0])) = (length s + 1)%nat) by (unfold zbytes; rewrite length_map, length_app; reflexivity).
    split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite LEN in Hi.
    destruct (KP (a + Z.of_nat i) ltac:(lia)) as [Hc Hx].
    destruct (GZ_RPRES_CLIENT _ _ _ m m' (a + Z.of_nat i) RP ltac:(rewrite LEN in H1; lia) Hc) as [E _].
    - intros [H|H]; [exact (NX (a + Z.of_nat i) ltac:(lia) H)| exact (Hx H)].
    - rewrite E. reflexivity.
  Qed.

  

  Lemma mode_charP : forall (c p pa : Z) (g : gzmode) (Q : machine_state -> Prop)
      (RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T6 : word) (F : bvmap 5 word) (fc : bv 32) (m m0 : mem)
      (j0 j1 j2 j3 j4 j5 j6 : list byte),
    0 < c < 256 -> 0 <= pa -> pa + 248 <= 2^64 -> mem_inv psegsS m ->
    rw_cells psegsS m pa (scells g j0 j1 j2 j3 j4 j5 j6) ->
    Frame.munch [(pa, pa + 248)] m0 m -> Frame.wmono psegsS m0 m ->
    (forall (g' : gzmode) (m' : mem) (T5' T6' : word), scan1 c g = Some g' -> mem_inv psegsS m' ->
       rw_cells psegsS m' pa (scells g' j0 j1 j2 j3 j4 j5 j6) ->
       Frame.munch [(pa, pa + 248)] m0 m' -> Frame.wmono psegsS m0 m' ->
       evt psegsS Q (MS (sregs RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 p pa g' T5' T6')
                         F (Z_to_bv 64 (AddrPS.f_gz_open + 212)) fc None m' (seg_rom psegsS))) ->
    (scan1 c g = None -> forall T5' T6' : word,
       evt psegsS Q (MS (sregs RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 p pa g T5' T6')
                         F (Z_to_bv 64 (AddrPS.f_gz_open + 604)) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (sregs RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 p pa g (Z_to_bv 64 c) T6)
                       F (Z_to_bv 64 (AddrPS.f_gz_open + 224)) fc None m (seg_rom psegsS)).
  Proof using All.
    intros c p pa g Q RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T6 F fc m m0 j0 j1 j2 j3 j4 j5 j6 Hc HP0 HP1 MI CS MU WM
      KOK KPL.
    unfold scells in CS. unfold sregs.
     
    zstep. zstep.
    rewrite (bv_ltu_lit 9 (c + -48) ltac:(lia)).
     
    assert (SKIP : ((48 <=? c) && (c <=? 57)) = false -> c <> 114 -> c <> 119 -> c <> 97 -> c <> 43 -> c <> 101 ->
                   c <> 120 -> c <> 102 -> c <> 104 -> c <> 82 -> c <> 70 -> c <> 71 -> c <> 78 -> c <> 84 ->
                   scan1 c g = Some g).
    { intros HD N114 N119 N97 N43 N101 N120 N102 N104 N82 N70 N71 N78 N84. unfold scan1. rewrite HD.
      repeat match goal with |- context [if c =? ?k then _ else _] =>
        replace (c =? k) with false by (symmetry; apply Z.eqb_neq; assumption) end.
      reflexivity. }
    destruct ((48 <=? c) && (c <=? 57)) eqn:HD.
    -  
      apply andb_true_iff in HD. destruct HD as [HD1 HD2]. apply Z.leb_le in HD1, HD2.
      replace (9 <? (c + -48) mod 2^64) with false by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
      cbn [negb]. if_lit.
      zstep. zstep. zstep.
      replace (Z.land c 255) with c in *
        by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      eapply KOK with (g' := mkMode (gm_mode g) (c - 48) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                               (gm_nonblock g)); [| exact MI| exact CS| exact MU| exact WM].
      unfold scan1. replace ((48 <=? c) && (c <=? 57)) with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia). reflexivity.
    -  
      assert (Bd : (9 <? (c + -48) mod 2^64) = true).
      { apply Z.ltb_lt. apply andb_false_iff in HD. destruct HD as [HD|HD]; apply Z.leb_gt in HD.
        - rewrite <- (Z.mod_add (c + -48) 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
        - rewrite Z.mod_small by lia. lia. }
      rewrite Bd. cbn [negb]. if_lit.
      zstep. zstep. rewrite (bv_ltu_lit 77 (c + -43) ltac:(lia)).
      destruct ((43 <=? c) && (c <=? 120)) eqn:HR.
      +  
        apply andb_true_iff in HR. destruct HR as [HR1 HR2]. apply Z.leb_le in HR1, HR2.
        replace (77 <? (c + -43) mod 2^64) with false by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
        if_lit.
        pose proof (Mem.ro_bytes_at psegsS m jt_base jt_bytes MI ltac:(unfold jt_base; lia)
                      ltac:(unfold jt_bytes, jt_base; rewrite length_map, length_seq; lia) jt_ro) as JTB.
        pose proof (Mem.bytes_at_ov_read psegsS m _ _ (Z.to_nat (4 * (c - 43))) 4 JTB
                      ltac:(unfold jt_bytes; rewrite length_map, length_seq; lia)) as HT.
        rewrite Z2Nat.id in HT by lia.
        replace (wa (jt_base + 4 * (c - 43))) with (Z_to_bv 64 (Z.shiftl (c + -43) 2 + jt_base)) in HT
          by (unfold wa; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
        zstep. zstep. zstep. zstep. zstep. clear JTB HT.
        change (bv_signed (bv_extract 0 32 (le_bytes_to_word (firstn 4 (skipn (Z.to_nat (4 * (c - 43))) jt_bytes))))
                + jt_base) with (jt_tgt c).
        rewrite (jt_tgt_ok c ltac:(lia)).
        destruct (Z.eqb_spec c 43) as [->|N43].
        {  
          replace (hoff 43) with 604 by reflexivity. rpc. exact (KPL eq_refl _ _). }
        destruct (Z.eqb_spec c 70) as [->|N70].
        {  
          replace (hoff 70) with 260 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) Z_FIXED (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 71) as [->|N71].
        {  
          replace (hoff 71) with 336 by reflexivity. rpc. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) (-1) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 78) as [->|N78].
        {  
          replace (hoff 78) with 292 by reflexivity. rpc. zstep. zstep. rewrite flags_or_N.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   true); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 82) as [->|N82].
        {  
          replace (hoff 82) with 316 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) Z_RLE (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 84) as [->|N84].
        {  
          replace (hoff 84) with 300 by reflexivity. rpc. zstep. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) 1 (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 97) as [->|N97].
        {  
          replace (hoff 97) with 348 by reflexivity. rpc. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode GZ_APPEND (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 101) as [->|N101].
        {  
          replace (hoff 101) with 284 by reflexivity. rpc. zstep. zstep. rewrite flags_or_e.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) true
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 102) as [->|N102].
        {  
          replace (hoff 102) with 308 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) Z_FILTERED (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 104) as [->|N104].
        {  
          replace (hoff 104) with 276 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) Z_HUFFMAN_ONLY (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 114) as [->|N114].
        {  
          replace (hoff 114) with 324 by reflexivity. rpc. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode GZ_READ (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 119) as [->|N119].
        {  
          replace (hoff 119) with 360 by reflexivity. rpc. zstep. zstep. zstep.
          eapply KOK with (g' := mkMode GZ_WRITE (gm_level g) (gm_strategy g) (gm_direct g) (gm_excl g) (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
        destruct (Z.eqb_spec c 120) as [->|N120].
        {  
          replace (hoff 120) with 268 by reflexivity. rpc. zstep. zstep.
          eapply KOK with (g' := mkMode (gm_mode g) (gm_level g) (gm_strategy g) (gm_direct g) true (gm_cloexec g)
                                   (gm_nonblock g)); [reflexivity| exact MI| exact CS| exact MU| exact WM]. }
         
        replace (hoff c) with 212.
        2:{ unfold hoff. repeat match goal with |- context [if c =? ?k then _ else _] =>
              replace (c =? k) with false by (symmetry; apply Z.eqb_neq; assumption) end. reflexivity. }
        rpc.
        eapply KOK with (g' := g); [| exact MI| exact CS| exact MU| exact WM].
        apply SKIP; first [reflexivity| assumption].
      +  
        replace (77 <? (c + -43) mod 2^64) with true.
        2:{ symmetry. apply Z.ltb_lt. apply andb_false_iff in HR. destruct HR as [HR|HR]; apply Z.leb_gt in HR.
            - rewrite <- (Z.mod_add (c + -43) 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
            - rewrite Z.mod_small by lia. lia. }
        if_lit.
        apply andb_false_iff in HR.
        eapply KOK with (g' := g); [| exact MI| exact CS| exact MU| exact WM].
        apply SKIP; [reflexivity| ..]; destruct HR as [HR|HR]; apply Z.leb_gt in HR; lia.
  Qed.

   
  Lemma bytes_at_munch1 : forall (m m' : mem) l h A bs, bytes_at psegsS m A bs -> Frame.munch [(l, h)] m m' ->
    (forall i, 0 <= i < Z.of_nat (length bs) -> A + i < l \/ h <= A + i) -> bytes_at psegsS m' A bs.
  Proof using All.
    intros m m' l h A bs (Ha & Hl & H) MU AP. split; [lia|]. split; [lia|].
    intros i Hi. unfold mrd. rewrite (munch1w m m' l h _ MU); [apply H; exact Hi|].
    rewrite wa_unsigned by lia. specialize (AP (Z.of_nat i) ltac:(lia)). lia.
  Qed.

  

  Lemma mode_loopP : forall (rest : list Z) (c p pa : Z) (g : gzmode) (Q : machine_state -> Prop)
      (RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T6 : word) (F : bvmap 5 word) (fc : bv 32) (m m0 : mem)
      (j0 j1 j2 j3 j4 j5 j6 : list byte),
    0 < c < 256 -> Forall (fun c => 0 < c < 256) rest -> 0 <= pa -> pa + 248 <= 2^64 ->
    bytes_at psegsS m0 p (zbytes (rest ++ [0])) ->
    (forall i, 0 <= i <= Z.of_nat (length rest) -> p + i < pa \/ pa + 248 <= p + i) ->
    mem_inv psegsS m -> rw_cells psegsS m pa (scells g j0 j1 j2 j3 j4 j5 j6) ->
    Frame.munch [(pa, pa + 248)] m0 m -> Frame.wmono psegsS m0 m ->
    (forall (g' : gzmode) (m' : mem) (T5' T6' : word), gz_scan (c :: rest) g = Some g' -> mem_inv psegsS m' ->
       rw_cells psegsS m' pa (scells g' j0 j1 j2 j3 j4 j5 j6) ->
       Frame.munch [(pa, pa + 248)] m0 m' -> Frame.wmono psegsS m0 m' ->
       evt psegsS Q (MS (sregs RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 (p + Z.of_nat (length rest) + 1) pa g' T5' T6')
                         F (Z_to_bv 64 (AddrPS.f_gz_open + 372)) fc None m' (seg_rom psegsS))) ->
    (gz_scan (c :: rest) g = None -> forall (g' : gzmode) (m' : mem) (p' : Z) (T5' T6' : word), mem_inv psegsS m' ->
       rw_cells psegsS m' pa (scells g' j0 j1 j2 j3 j4 j5 j6) ->
       Frame.munch [(pa, pa + 248)] m0 m' -> Frame.wmono psegsS m0 m' ->
       evt psegsS Q (MS (sregs RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 p' pa g' T5' T6')
                         F (Z_to_bv 64 (AddrPS.f_gz_open + 604)) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (sregs RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 p pa g (Z_to_bv 64 c) T6)
                       F (Z_to_bv 64 (AddrPS.f_gz_open + 224)) fc None m (seg_rom psegsS)).
  Proof using All.
    induction rest as [|c' rest IH]; intros c p pa g Q RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T6 F fc m m0
      j0 j1 j2 j3 j4 j5 j6 Hc HF HP0 HP1 MB AP MI CS MU WM KEND KPLUS.
    -  
      apply (mode_charP c p pa g Q RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T6 F fc m m0 j0 j1 j2 j3 j4 j5 j6 Hc HP0 HP1 MI
               CS MU WM).
      + intros g' m' T5' T6' E1 MI' CS' MU' WM'.
        pose proof (bytes_at_munch1 m0 m' pa (pa + 248) p _ MB MU'
                      ltac:(intros i Hi; apply AP; cbn in Hi |- *; lia)) as MB'.
        pose proof (Mem.bytes_at_ov_read psegsS m' _ _ 0 1 MB' ltac:(cbn; lia)) as HR.
        cbn [firstn skipn zbytes map app] in HR.
        change (Z.of_nat 0) with 0 in HR. rewrite Z.add_0_r in HR. unfold wa in HR.
        unfold sregs.
         
        zstep. zstep. zstep. rewrite ?(unsigned_lit8 0 ltac:(lia)). br_t B0.
        replace (p + 1) with (p + Z.of_nat (length (@nil Z)) + 1) by (cbn; lia).
        eapply KEND; [| exact MI'| exact CS'| exact MU'| exact WM'].
        rewrite gz_scan_cons, E1. reflexivity.
      + intros E1 T5' T6'. apply (KPLUS ltac:(rewrite gz_scan_cons, E1; reflexivity) g m p T5' T6' MI CS MU WM).
    -  
      inversion HF as [|c'' rest' Hc' HF']; subst c'' rest'.
      apply (mode_charP c p pa g Q RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T6 F fc m m0 j0 j1 j2 j3 j4 j5 j6 Hc HP0 HP1 MI
               CS MU WM).
      + intros g' m' T5' T6' E1 MI' CS' MU' WM'.
        pose proof (bytes_at_munch1 m0 m' pa (pa + 248) p _ MB MU'
                      ltac:(intros i Hi; apply AP; unfold zbytes in Hi; rewrite length_map, length_app in Hi;
                            cbn [length] in Hi |- *; lia)) as MB'.
        pose proof (Mem.bytes_at_ov_read psegsS m' _ _ 0 1 MB'
                      ltac:(unfold zbytes; rewrite length_map; cbn; lia)) as HR.
        cbn [firstn skipn zbytes map app] in HR. change (firstn 0 ?l) with (@nil byte) in HR.
        change (Z.of_nat 0) with 0 in HR. rewrite Z.add_0_r in HR. unfold wa in HR.
        unfold sregs.
         
        zstep. zstep. zstep. rewrite !(unsigned_lit8 c' ltac:(lia)). br_f Bc'.
         
        refine (IH c' (p + 1) pa g' Q RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T6' F fc m' m0 j0 j1 j2 j3 j4 j5 j6
                  Hc' HF' HP0 HP1 _ _ MI' CS' MU' WM' _ _).
        * cbn [zbytes map app] in MB. change (Z_to_bv 8 c' :: map (Z_to_bv 8) (rest ++ [0])) with ([Z_to_bv 8 c'] ++ zbytes (rest ++ [0])) in MB.
          apply (proj1 (Mem.bytes_at_app psegsS m0 p _ _)) in MB. destruct MB as [_ MB]. exact MB.
        * intros i Hi. specialize (AP (i + 1) ltac:(cbn [length]; lia)). lia.
        * intros g'' m'' T5'' T6'' E2 MI'' CS'' MU'' WM''.
          replace (p + 1 + Z.of_nat (length rest) + 1) with (p + Z.of_nat (length (c' :: rest)) + 1)
            by (cbn [length]; lia).
          apply (KEND g'' m'' T5'' T6'' ltac:(rewrite gz_scan_cons, E1; exact E2) MI'' CS'' MU'' WM'').
        * intros E2. apply KPLUS. rewrite gz_scan_cons, E1. exact E2.
      + intros E1 T5' T6'. apply (KPLUS ltac:(rewrite gz_scan_cons, E1; reflexivity) g m p T5' T6' MI CS MU WM).
  Qed.

  

  Lemma mode_decideP : forall (p pa : Z) (g : gzmode) (Q : machine_state -> Prop)
      (RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T5 T6 : word) (F : bvmap 5 word) (fc : bv 32) (m m0 : mem)
      (j0 j1 j2 j3 j4 j5 j6 : list byte),
    scan_ok g -> 0 <= pa -> pa + 248 <= 2^64 -> mem_inv psegsS m ->
    rw_cells psegsS m pa (scells g j0 j1 j2 j3 j4 j5 j6) ->
    Frame.munch [(pa, pa + 248)] m0 m -> Frame.wmono psegsS m0 m ->
    (forall (gm : gzmode) (m' : mem) (A2 : word), gz_mode_fin g = Some gm -> mem_inv psegsS m' ->
       rw_cells psegsS m' pa (scells gm j0 j1 j2 j3 j4 j5 j6) ->
       Frame.munch [(pa, pa + 248)] m0 m' -> Frame.wmono psegsS m0 m' ->
       evt psegsS Q (MS (dregs RA SPw GP TP S0 S3 S6 (Z_to_bv 64 (oflag_base gm)) S8 S9 S10 S11 p pa gm A2 T5 T6)
                         F (Z_to_bv 64 (AddrPS.f_gz_open + 452)) fc None m' (seg_rom psegsS))) ->
    (gz_mode_fin g = None -> forall (S7' A2 : word),
       evt psegsS Q (MS (dregs RA SPw GP TP S0 S3 S6 S7' S8 S9 S10 S11 p pa g A2 T5 T6)
                         F (Z_to_bv 64 (AddrPS.f_gz_open + 604)) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (sregs RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 p pa g T5 T6)
                       F (Z_to_bv 64 (AddrPS.f_gz_open + 372)) fc None m (seg_rom psegsS)).
  Proof using All.
    intros p pa g Q RA SPw GP TP S0 S3 S6 S7 S8 S9 S10 S11 T5 T6 F fc m m0 j0 j1 j2 j3 j4 j5 j6 Hok HP0 HP1 MI CS MU WM
      KACC KREF.
    destruct g as [md lv st dr ex ce nb]. destruct Hok as (HM & HD & _ & _). cbn [gm_mode gm_direct] in HM, HD.
    unfold scells in CS. unfold sregs.
    destruct ex; destruct HM as [ -> | [ -> | [ -> | -> ] ] ]; destruct HD as [ -> | [ -> | -> ] ].
    1-8: walk_until 452 604.
    9-16: walk_until 452 604.
    17-24: walk_until 452 604.
    all: first [ eapply (KACC (mkMode 7247 lv st 1 true ce nb)); [reflexivity| exact MI| exact CS| exact MU| exact WM]
               | eapply (KACC (mkMode 7247 lv st 1 false ce nb)); [reflexivity| exact MI| exact CS| exact MU| exact WM]
               | eapply (KACC (mkMode _ lv st _ true ce nb)); [reflexivity| exact MI| exact CS| exact MU| exact WM]
               | eapply (KACC (mkMode _ lv st _ false ce nb)); [reflexivity| exact MI| exact CS| exact MU| exact WM]
               | apply KREF; reflexivity ].
  Qed.

  Lemma GZ_RHEAP_TLS : forall st LB m i, RHEAP st LB m -> 0 <= i < 8 ->
    ~ GzCallP.gz_in_blks LB (bv_unsigned (Z_to_bv 64 RATPS) - 48 + i).
  Proof using All. intros st LB m i HR Hi HB. exact (GZ_RHEAP_TLS0 st LB m _ HR HB ltac:(lia)). Qed.

   
  Lemma pre_k : forall (D' TICKS' : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra RA2 sp tp : word)
      (fc : bv 32) (lo B : Z) (X1 : Z -> Prop) (st1 : PState) (d1 : DS) (m1 : mem) (LBL1 : list block) (fc1 : bv 32),
    0 <= D' -> D' + 80 <= GZOPEN_STACK_S ->
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, X1 a -> GzCallP.gz_in_blks (LB ++ LBL) a) ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + TICKS' < 2^31 ->
    stk psegsS m1 lo (bv_unsigned sp - 80) -> bv_unsigned RA2 mod 2 = 0 ->
    cpre D' TICKS' m1 st1 d1 LB LBL1 RA2 (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc1 lo B.
  Proof using All.
    intros D' TICKS' m st d LB LBL ra RA2 sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 HD0 HD1 PRE P1 X1B S1 C1 A1 A1T STK RA2E.
    pose proof PRE as PRE'. destruct PRE' as ((HR & _) & (HTP & HSP16 & HRA & _ & _ & _ & _ & _ & _ & HAT & _)).
    assert (X1T : forall i, 0 <= i < 8 -> ~ X1 (bv_unsigned tp - 48 + i)).
    { intros i Hi HX. pose proof (X1B _ HX) as HB. subst tp. exact (GZ_RHEAP_TLS st _ m i HR Hi HB). }
    pose proof (GzDpostSeqP.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RATPS prelro0S rclientS GZ_PRELRO_RPRES GZ_RPRES_CLIENT GZ_TLS_CLIENT
                  GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS GZOPEN_STACK_S TICKS'
                  m st d LB LBL ra ra sp tp fc lo B X1 st1 d1 m1 LBL1 fc1 PRE P1 X1B X1T
                  ltac:(lia) HRA S1 C1 A1 A1T) as PRE1.
    destruct P1 as ((MI1 & _) & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (S16 : (bv_unsigned sp - 80) mod 16 = 0).
    { rewrite <- (Z.mod_add (bv_unsigned sp - 80) 5 16) by lia.
      replace (bv_unsigned sp - 80 + 5 * 16) with (bv_unsigned sp) by lia. exact HSP16. }
    apply (cpre_lower GZOPEN_STACK_S TICKS' 80 D' TICKS' m1 m1 st1 d1 LB LBL1 ra RA2 sp tp fc1 lo B);
      [lia| exact HD0| lia| lia| exact PRE1| intros x _; reflexivity|
       intros a Ha _; split; [reflexivity| exact (fun H => H)]| apply Frame.wmono_refl| exact MI1| exact STK| exact S16| exact RA2E].
  Qed.

   
  Lemma cpost_drop_fresh : forall (sp tp : word) (LB LBL : list block) (X W : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL (fun a => X a \/ W a) lo m st' d' m' LBL' fc' B ->
    (forall a, W a -> ~ rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
    (forall a, W a -> ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof using All.
    intros sp tp LB LBL X W lo m st' d' m' LBL' fc' B ((MI & ST & RA & RH & LR & RP & SC & EC & SR & LS) & XP) WC WB.
    assert (RP' : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => X a \/ GzCallP.gz_xsys SYS_B sched_fp tp a) m m').
    { apply (GZ_RPRES_RESTRICT _ _ _ _ _ _ RP). intros a [[H|H]|H] Hc; [left; exact H| exfalso; exact (WC a H Hc)| right; exact H]. }
    assert (LS' : forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)).
    { intros k Hk. destruct (LS k Hk) as [H|H]; [left; exact H| right]. intros a Ha.
      destruct (H a Ha) as [Hx|Hw]; [exact Hx| exfalso].
      apply (WB a Hw). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. }
    exact (conj (conj MI (conj ST (conj RA (conj RH (conj LR (conj RP' (conj SC (conj EC (conj SR LS'))))))))) XP).
  Qed.


  Lemma keep_blk : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell) (k : block),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> In k (LB ++ LBL) ->
    blk_addr k <= S -> S + Z.of_nat (cells_size cs) <= blk_addr k + blk_size k ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys SYS_B sched_fp tp a) ->
    rw_cells psegsS m1 S cs -> rw_cells psegsS m2 S cs.
  Proof using All.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs k ((_ & _ & _ & _ & _ & RP & _) & _) Hk HS1 HS2 HX C.
    apply (DrvAgree.rw_cells_magree psegsS _ m1 m2 S cs (magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. split; [apply GZ_RCLIENT_BLK0; exists k; split; [exact Hk| lia]|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.



   
  Lemma tsys_pre : forall (Dw : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
      (lo B : Z) (X : Z -> Prop) (stX : PState) (dX : DS) (mX : mem) (LBLX : list block) (fcX : bv 32),
    0 <= Dw -> Dw + 80 <= GZOPEN_STACK_S ->
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL X lo m stX dX mX LBLX fcX B ->
    TrampSysStmt.sys_pre psegsS SYS_B Dw mX (DslZlibS.zt_sys (DState.d_t dX)) (Z_to_bv 64 (bv_unsigned sp + -80)) tp lo
    /\ TrampSysStmt.errno_pre psegsS SYS_B Dw mX (Z_to_bv 64 (bv_unsigned sp + -80)) tp
         (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t dX))).
  Proof using All.
    intros Dw m st d LB LBL ra sp tp fc lo B X stX dX mX LBLX fcX HD0 HD
      ((_ & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & HT164) & (_ & EAP & EAP2) & _ & HATOP & _) & _)
      ((MIX & STX & _ & _ & _ & _ & SCX & ECX & _) & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp + -80)
      by (rewrite unsigned_lit by lia; reflexivity).
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre. rewrite USP.
    destruct (Frame.stk_split psegsS mX lo (bv_unsigned sp + -80) (bv_unsigned sp) STX ltac:(lia)) as [STa _].
    split; [split; [exact SCX|]; split; [exact STa|]; split; [lia|]; split; [exact MIX|]; split; [lia| exact HT164]|].
    split; [exact ECX|]. split; [lia| exact EAP2].
  Qed.

  

  Lemma tsys_post : forall (Dw : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word) (fc : bv 32)
      (lo B : Z) (stX : PState) (dX : DS) (mX : mem) (LBLX : list block) (fcX : bv 32) (m' : mem) (s' : SysState.sysS)
      (e' : Z),
    0 <= Dw -> Dw + 80 <= GZOPEN_STACK_S ->
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    Frame.munch ([(bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) - Dw, bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)));
                  (TrampSysStmt.PLAN_TAB SYS_B, TrampSysStmt.SYS_END SYS_B)] ++ [TrampSysStmt.errno_ivl tp]) mX m' ->
    Frame.wmono psegsS mX m' -> mem_inv psegsS m' -> stk psegsS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80))) ->
    TrampSysStmt.sys_cells psegsS SYS_B m' s' -> rw_cells psegsS m' (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
    stk psegsS m' (bv_unsigned sp - 80) (bv_unsigned sp) ->
    cpost sp tp LB LBL (fun _ => False) lo m stX (dsys dX s' e') m' LBLX fcX B.
  Proof using All.
    intros Dw m st d LB LBL ra sp tp fc lo B stX dX mX LBLX fcX m' s' e' HD0 HD CP INV EDS EDC EDA EDT MU WM MI' ST' SC' EC'
      STF.
    pose proof CP as CP'. destruct CP' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) & _).
    pose proof INV as INV'. destruct INV' as ((_ & STX & _) & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    destruct (Frame.stk_split psegsS mX lo (bv_unsigned sp - 80) (bv_unsigned sp) STX ltac:(lia)) as [STa _].
    pose proof (pre_k Dw 0 m st d LB LBL ra (Z_to_bv 64 0) sp tp fc lo B _ stX dX mX LBLX fcX HD0 HD CP INV
                  (fun a H => False_ind _ H) EDS EDC EDA ltac:(lia) STa ltac:(reflexivity)) as CPk.
    pose proof (GzWalkKitP.gzk_tsys_cpost psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_RPRES_X GZ_SCHED_APART_TSYS0
                  GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0 Dw 0 mX m' stX dX (dsys dX s' e') LB LBLX (Z_to_bv 64 0)
                  (Z_to_bv 64 (bv_unsigned sp - 80)) tp fcX lo B HD0 CPk MU WM MI' ST' SC' EC'
                  eq_refl eq_refl eq_refl eq_refl) as CPc.
    pose proof (inv_extend GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B _ _ stX dX mX LBLX fcX
                  stX (dsys dX s' e') m' LBLX fcX ltac:(lia) CP INV (fun a H => False_ind _ H)
                  (fun i _ H => H) EDS EDC EDA ltac:(lia) CPc STF) as INV2.
    exact (cpost_weaken _ _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ INV2
             (fun a H => match H with or_introl h => h | or_intror h => h end)).
  Qed.

  

  Lemma tsys_outside_blk : forall (Dw : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (stX : PState) (LBX : list block) (mX : mem) (a : Z),
    0 <= Dw -> Dw + 80 <= GZOPEN_STACK_S ->
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    RHEAP stX LBX mX -> GzCallP.gz_in_blks LBX a ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside
      ([(bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) - Dw, bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)));
        (TrampSysStmt.PLAN_TAB SYS_B, TrampSysStmt.SYS_END SYS_B)] ++ [TrampSysStmt.errno_ivl tp]) a.
  Proof using All.
    intros Dw m st d LB LBL ra sp tp fc lo B stX LBX mX a HD0 HD CP RH Hin.
    pose proof CP as CP'. destruct CP' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    destruct Hin as (k & Hk & Hka). pose proof (GZ_RHEAP_BELOW _ _ _ _ RH Hk) as (_ & _ & KB).
    pose proof (GZ_HEAP_APART_XSYS _ _ _ a RH (ex_intro _ k (conj Hk Hka))) as NX. rewrite <- HTP in NX.
    unfold GzCallP.gz_xsys in NX. rewrite unsigned_lit by lia.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside TrampSysStmt.errno_ivl app fst snd].
    split; [lia|]. split; [intros H; apply NX; left; exact H|].
    split; [intros H; apply NX; right; left; exact H| exact I].
  Qed.
  Lemma tsys_outside_frame : forall (Dw : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z) (a : Z),
    0 <= Dw -> Dw + 80 <= GZOPEN_STACK_S ->
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp - 80 <= a < bv_unsigned sp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside
      ([(bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) - Dw, bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)));
        (TrampSysStmt.PLAN_TAB SYS_B, TrampSysStmt.SYS_END SYS_B)] ++ [TrampSysStmt.errno_ivl tp]) a.
  Proof using All.
    intros Dw m st d LB LBL ra sp tp fc lo B a HD0 HD CP Ha.
    pose proof CP as CP'. destruct CP' as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0.
    pose proof (frame_not_xsys GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ltac:(lia) CP a Ha) as NX.
    unfold GzCallP.gz_xsys in NX. rewrite unsigned_lit by lia.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside TrampSysStmt.errno_ivl app fst snd].
    split; [lia|]. split; [intros H; apply NX; left; exact H|].
    split; [intros H; apply NX; right; left; exact H| exact I].
  Qed.

  

  Lemma fcntl_call : forall (Q : machine_state -> Prop) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 : word) (fc : bv 32) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (LBLX : list block) (fcX : bv 32) (FX : bvmap 5 word)
      (RA T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6 : word) (fdv cmd : Z)
      (J : list byte) (pa pb : Z) (cs ps : list cell),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    A0 = Z_to_bv 64 fdv -> -2^31 <= fdv < 2^31 -> A1 = Z_to_bv 64 cmd -> -2^31 <= cmd < 2^31 ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS mX pa cs -> (forall a, pa <= a < pa + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    rw_cells psegsS mX pb ps -> (forall a, pb <= a < pb + Z.of_nat (cells_size ps) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    (forall (r e' : Z) (s' : SysState.sysS) (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fdv cmd
         (TrampSysStmt.int_of A2) = (r, e', s') ->
       cpost sp tp LB LBL (fun _ => False) lo m stX (dsys dX s' e') m' LBLX fcX B ->
       rw_cells psegsS m' (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsS m' pa cs -> rw_cells psegsS m' pb ps ->
       evt psegsS Q (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 S0 S1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6
                            a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         FX (ret_pc RA) fcX None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4
                          S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6)
                       FX (Z_to_bv 64 AddrPS.f_tramp_sys_fcntl) fcX None mX (seg_rom psegsS)).
  Proof using All.
    intros Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX RA T0 T1 T2 S0 S1 A0 A1 A2 A3
      A4 A5 A6 A7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6 fdv cmd J pa pb cs ps CP INV EDS EDC EDA EDT EA0 HFD EA1 HCMD
      FR CS HCS PS HPS K.
    pose proof HDSNP as HDS'. unfold snprintf_c_proof_r2.SNP_DEPTH in HDS'.
    pose proof INV as INV'. destruct INV' as ((_ & _ & _ & RHX & _) & _).
    destruct (tsys_pre 64 m st d LB LBL ra sp tp fc lo B _ stX dX mX LBLX fcX ltac:(lia) ltac:(lia) CP INV) as [SP EP].
    pose proof (HFCNTL RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4 S5 S6 S7
                  S8 S9 S10 S11 T3 T4 T5 T6 FX fcX mX _ _ fdv cmd lo SP EP EA0 HFD EA1 HCMD) as HC.
    pose proof (sys_fcntl_wrap (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fdv cmd
                  (TrampSysStmt.int_of A2)) as WR.
    destruct (SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t dX)) (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t dX))))
                fdv cmd (TrampSysStmt.int_of A2)) as [[r1 e1] s1'] eqn:E1.
    destruct (SysState.sys_fcntl (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fdv cmd
                (TrampSysStmt.int_of A2)) as [[r0 e0] s0'] eqn:E0.
    destruct WR as (-> & -> & WE).
    eapply evt_cut; [exact HC|].
    intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & Ems & MU & WM & MI' & ST' & SC' & EC').
    subst ms. rewrite WE in EC'.
    assert (FR' : rw_cells psegsS m' (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) FR).
      intros a Ha. cbn [cells_size csize] in Ha.
      apply (tsys_outside_frame 64 m st d LB LBL ra sp tp fc lo B a ltac:(lia) ltac:(lia) CP). lia. }
    apply (K r0 e0 s0' m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 eq_refl).
    - apply (tsys_post 64 m st d LB LBL ra sp tp fc lo B stX dX mX LBLX fcX m' s0' e0 ltac:(lia) ltac:(lia) CP INV EDS EDC
               EDA EDT MU WM MI' ST' SC' EC').
      pose proof (Frame.stk_of_rw_cells psegsS m' _ _ FR') as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia.
      replace (bv_unsigned sp) with (bv_unsigned sp + -80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))) at 2
        by lia.
      exact SK.
    - exact FR'.
    - apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) CS).
      intros a Ha. exact (tsys_outside_blk 64 m st d LB LBL ra sp tp fc lo B stX _ mX a ltac:(lia) ltac:(lia) CP RHX (HCS a Ha)).
    - apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) PS).
      intros a Ha. exact (tsys_outside_blk 64 m st d LB LBL ra sp tp fc lo B stX _ mX a ltac:(lia) ltac:(lia) CP RHX (HPS a Ha)).
  Qed.

   
  Lemma lseek_call : forall (Q : machine_state -> Prop) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 : word) (fc : bv 32) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (LBLX : list block) (fcX : bv 32) (FX : bvmap 5 word)
      (RA T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6 : word) (fdv off wh : Z)
      (J : list byte) (pa pb : Z) (cs ps : list cell),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    A0 = Z_to_bv 64 fdv -> -2^31 <= fdv < 2^31 -> A1 = Z_to_bv 64 off -> -2^63 <= off < 2^63 ->
    A2 = Z_to_bv 64 wh -> -2^31 <= wh < 2^31 ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS mX pa cs -> (forall a, pa <= a < pa + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    rw_cells psegsS mX pb ps -> (forall a, pb <= a < pb + Z.of_nat (cells_size ps) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    (forall (r e' : Z) (s' : SysState.sysS) (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fdv off wh = (r, e', s') ->
       cpost sp tp LB LBL (fun _ => False) lo m stX (dsys dX s' e') m' LBLX fcX B ->
       rw_cells psegsS m' (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsS m' pa cs -> rw_cells psegsS m' pb ps ->
       evt psegsS Q (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 S0 S1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6
                            a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         FX (ret_pc RA) fcX None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4
                          S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6)
                       FX (Z_to_bv 64 AddrPS.f_tramp_sys_lseek) fcX None mX (seg_rom psegsS)).
  Proof using All.
    intros Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX RA T0 T1 T2 S0 S1 A0 A1 A2 A3
      A4 A5 A6 A7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6 fdv off wh J pa pb cs ps CP INV EDS EDC EDA EDT EA0 HFD EA1 HOFF
      EA2 HWH FR CS HCS PS HPS K.
    pose proof HDSNP as HDS'. unfold snprintf_c_proof_r2.SNP_DEPTH in HDS'.
    pose proof INV as INV'. destruct INV' as ((_ & _ & _ & RHX & _) & _).
    destruct (tsys_pre 16 m st d LB LBL ra sp tp fc lo B _ stX dX mX LBLX fcX ltac:(lia) ltac:(lia) CP INV)
      as [(SC & STK & LOD' & MI & SAP & T164) (EC & EA & ES)].
    pose proof (HLSEEK RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4 S5 S6 S7
                  S8 S9 S10 S11 T3 T4 T5 T6 FX fcX mX _ _ fdv off wh lo SC EC STK LOD' EA0 HFD EA1 HOFF EA2 HWH MI EA SAP ES
                  T164) as HC.
    pose proof (sys_lseek_wrap (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fdv off wh) as WR.
    destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t dX)) (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t dX))))
                fdv off wh) as [[r1 e1] s1'] eqn:E1.
    destruct (SysState.sys_lseek (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) fdv off wh)
      as [[r0 e0] s0'] eqn:E0.
    destruct WR as (-> & -> & WE).
    eapply evt_cut; [exact HC|].
    intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & Ems & MU & WM & MI' & ST' & SC' & EC').
    subst ms. rewrite WE in EC'.
    assert (FR' : rw_cells psegsS m' (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) FR).
      intros a Ha. cbn [cells_size csize] in Ha.
      apply (tsys_outside_frame 16 m st d LB LBL ra sp tp fc lo B a ltac:(lia) ltac:(lia) CP). lia. }
    apply (K r0 e0 s0' m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 eq_refl).
    - apply (tsys_post 16 m st d LB LBL ra sp tp fc lo B stX dX mX LBLX fcX m' s0' e0 ltac:(lia) ltac:(lia) CP INV EDS EDC
               EDA EDT MU WM MI' ST' SC' EC').
      pose proof (Frame.stk_of_rw_cells psegsS m' _ _ FR') as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia.
      replace (bv_unsigned sp) with (bv_unsigned sp + -80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))) at 2
        by lia.
      exact SK.
    - exact FR'.
    - apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) CS).
      intros a Ha. exact (tsys_outside_blk 16 m st d LB LBL ra sp tp fc lo B stX _ mX a ltac:(lia) ltac:(lia) CP RHX (HCS a Ha)).
    - apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) PS).
      intros a Ha. exact (tsys_outside_blk 16 m st d LB LBL ra sp tp fc lo B stX _ mX a ltac:(lia) ltac:(lia) CP RHX (HPS a Ha)).
  Qed.

   
  Lemma open_call : forall (Q : machine_state -> Prop) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 : word) (fc : bv 32) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (LBLX : list block) (fcX : bv 32) (FX : bvmap 5 word)
      (RA T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6 : word) (flags : Z)
      (J : list byte) (pa pb : Z) (cs ps : list cell),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    A1 = Z_to_bv 64 flags -> -2^31 <= flags < 2^31 ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS mX pa cs -> (forall a, pa <= a < pa + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    rw_cells psegsS mX pb ps -> (forall a, pb <= a < pb + Z.of_nat (cells_size ps) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    (forall (r e' : Z) (s' : SysState.sysS) (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       SysState.sys_open (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) flags = (r, e', s') ->
       cpost sp tp LB LBL (fun _ => False) lo m stX (dsys dX s' e') m' LBLX fcX B ->
       rw_cells psegsS m' (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsS m' pa cs -> rw_cells psegsS m' pb ps ->
       evt psegsS Q (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 S0 S1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6
                            a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         FX (ret_pc RA) fcX None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4
                          S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6)
                       FX (Z_to_bv 64 AddrPS.f_tramp_sys_open) fcX None mX (seg_rom psegsS)).
  Proof using All.
    intros Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX RA T0 T1 T2 S0 S1 A0 A1 A2 A3
      A4 A5 A6 A7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 T3 T4 T5 T6 flags J pa pb cs ps CP INV EDS EDC EDA EDT EA1 HFL
      FR CS HCS PS HPS K.
    pose proof HDSNP as HDS'. unfold snprintf_c_proof_r2.SNP_DEPTH in HDS'.
    pose proof INV as INV'. destruct INV' as ((_ & _ & _ & RHX & _) & _).
    destruct (tsys_pre 96 m st d LB LBL ra sp tp fc lo B _ stX dX mX LBLX fcX ltac:(lia) ltac:(lia) CP INV) as [SP EP].
    pose proof (HOPEN RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 A0 A1 A2 A3 A4 A5 A6 A7 S2 S3 S4 S5 S6 S7
                  S8 S9 S10 S11 T3 T4 T5 T6 FX fcX mX _ _ flags lo SP EP EA1 HFL) as HC.
    pose proof (sys_open_wrap (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) flags) as WR.
    destruct (SysState.sys_open (DslZlibS.zt_sys (DState.d_t dX)) (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t dX))))
                flags) as [[r1 e1] s1'] eqn:E1.
    destruct (SysState.sys_open (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) flags)
      as [[r0 e0] s0'] eqn:E0.
    destruct WR as (-> & -> & WE).
    eapply evt_cut; [exact HC|].
    intros ms (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & Ems & MU & WM & MI' & ST' & SC' & EC').
    subst ms. rewrite WE in EC'.
    assert (FR' : rw_cells psegsS m' (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) FR).
      intros a Ha. cbn [cells_size csize] in Ha.
      apply (tsys_outside_frame 96 m st d LB LBL ra sp tp fc lo B a ltac:(lia) ltac:(lia) CP). lia. }
    apply (K r0 e0 s0' m' t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 eq_refl).
    - apply (tsys_post 96 m st d LB LBL ra sp tp fc lo B stX dX mX LBLX fcX m' s0' e0 ltac:(lia) ltac:(lia) CP INV EDS EDC
               EDA EDT MU WM MI' ST' SC' EC').
      pose proof (Frame.stk_of_rw_cells psegsS m' _ _ FR') as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 80) with (bv_unsigned sp + -80) by lia.
      replace (bv_unsigned sp) with (bv_unsigned sp + -80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))) at 2
        by lia.
      exact SK.
    - exact FR'.
    - apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) CS).
      intros a Ha. exact (tsys_outside_blk 96 m st d LB LBL ra sp tp fc lo B stX _ mX a ltac:(lia) ltac:(lia) CP RHX (HCS a Ha)).
    - apply (DrvAgree.rw_cells_magree psegsS _ mX m' _ _ (DrvAgree.magree_of_munch psegsS _ _ _ MU WM) PS).
      intros a Ha. exact (tsys_outside_blk 96 m st d LB LBL ra sp tp fc lo B stX _ mX a ltac:(lia) ltac:(lia) CP RHX (HPS a Ha)).
  Qed.

  

  Lemma free_tail : forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) (st : PState) (d : DS) (LB LBL : list block) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (fcX : bv 32) (FX : bvmap 5 word) (kS : block) (pa : Z) (J : list byte)
      (RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' T3 T4 T5 T6 : word),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX (kS :: LBL) fcX B ->
    DState.d_blocks dX = (Z.to_N (DState.d_alloc_n d), (blk_id kS, 248)) :: DState.d_blocks d ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    blk_addr kS = pa -> blk_size kS = 248 ->
    (forall k, bv_unsigned k <> 10 ->
       LinuxProcessSemantics.Riscv.Sem.reg_get FX k = LinuxProcessSemantics.Riscv.Sem.reg_get F k) ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (ZHooksS.gh_free hk (Z.to_N (DState.d_alloc_n d))) (fun _ => ZIface.sret None)) dX)
      stX
      (GzOpenS.gz_open_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS gz_defrep
         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B m d)
      (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0' S1' (Z_to_bv 64 pa) A1 A2 A3 A4 A5 A6 A7 S2' S3' S4'
               S5' S6' S7' s8 s9 s10 s11 T3 T4 T5 T6)
          FX (Z_to_bv 64 (AddrPS.f_gz_open + 604)) fcX None mX (seg_rom psegsS)).
  Proof using All.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st d LB LBL lo B stX dX mX fcX FX kS pa J
      RA T0 T1 T2 S0' S1' A1 A2 A3 A4 A5 A6 A7 S2' S3' S4' S5' S6' S7' T3 T4 T5 T6 CP INV EDB EDS EDC EDA EDT AkS SkS FXF FR.
    pose proof CP as CP'. unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP'.
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MI & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof INV as INV'. destruct INV' as ((MIX & STX & _ & RHX & LRX & _) & _).
    set (self := Z.to_N (DState.d_alloc_n d)) in *.
    assert (BH : bmapS (DState.d_blocks dX) (kS :: LBL) self = Some kS) by (rewrite EDB; apply GZ_BMAP_HEAD0).
    assert (IkS : In kS (LB ++ kS :: LBL)) by (apply in_or_app; right; left; reflexivity).
    pose proof (GZ_RHEAP_BELOW _ _ _ _ RHX IkS) as (PS0 & _ & PSB). rewrite AkS, SkS in PSB. rewrite AkS in PS0.
    assert (IL : GzCloseCalleeS.ids_listed bmapS dX (kS :: LBL) [self]).
    { split; [constructor; [intros Hn; inversion Hn| constructor]|].
      intros b [<-|[]]. split.
      - rewrite EDB. cbn. rewrite N.eqb_refl. discriminate.
      - exists kS. split; [exact BH| left; reflexivity]. }
    assert (USP : bv_unsigned sp + -80 = bv_unsigned sp - 80) by lia.
    assert (DP80 : 80 <= GZOPEN_STACK_S) by lia.
    destruct (Frame.stk_split psegsS mX lo (bv_unsigned sp - 80) (bv_unsigned sp) STX ltac:(lia)) as [STK _].
     
    to_evtP. pcv. zstep. apply evt_done.
    eapply zseq with (l2 := []).
    { reflexivity. }
    { intros l. reflexivity. }
    { eapply HFREE with (LB := LB) (LBL := kS :: LBL) (lo := lo) (B := B) (b := self) (k := kS).
      - exact IL.
      - exact BH.
      - rewrite unsigned_lit by lia. symmetry. exact AkS.
      - rewrite USP.
        eapply (pre_k FREE_STACK_S 0 m st d LB LBL ra _ sp tp fc lo B _ stX dX mX (kS :: LBL) fcX);
          [exact (proj1 HDF)| exact (proj2 HDF)| exact CP| exact INV| intros a []| exact EDS| exact EDC| exact EDA| lia|
           exact STK| rewrite unsigned_lit by lia; reflexivity]. }
    intros d' st' ms' ((t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                        & F' & fc' & m' & LBL' & E' & CP2 & FP2 & _) & FRG).
    subst ms'. cbn in FRG.
    match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
      replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite USP in CP2, FR.
    assert (USP' : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80) by (rewrite unsigned_lit by lia; reflexivity).
     
    assert (WK : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kS :: LBL)) [self] a -> pa <= a < pa + 248).
    { intros a (b & k & [<-|[]] & Lk & Hk). rewrite BH in Lk. injection Lk as <-. rewrite AkS, SkS in Hk. exact Hk. }
    assert (FR2 : rw_cells psegsS m' (bv_unsigned sp - 80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (keep_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ CP2 USP'); [| exact FR]. intros a Ha. cbn [cells_size csize] in Ha.
      split; [intros Hw; pose proof (WK a Hw); lia| exact (frame_not_xsys _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP a ltac:(lia))]. }
    assert (STK2 : stk psegsS m' (bv_unsigned sp - 80) (bv_unsigned sp)).
    { pose proof (Frame.stk_of_rw_cells psegsS m' _ _ FR2) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp - 80 + Z.of_nat (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + (8 + 0))))))))))) with (bv_unsigned sp)
        in SK by lia. exact SK. }
    pose proof (inv_extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DP80 CP INV (fun a H => False_ind _ H)
                  (fun i _ H => H) EDS EDC EDA ltac:(lia) CP2 STK2) as INV2.
    assert (WC : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kS :: LBL)) [self] a ->
                   ~ rclientS (LB ++ LBL) (bv_unsigned sp) a).
    { intros a Hw Hc. pose proof (WK a Hw) as Ha.
      destruct (fresh_apart _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; lia)) as [(k & Hk & Hka) Hnin].
      exact (GZ_RCLIENT_FRESH stX (LB ++ LBL) (LB ++ kS :: LBL) mX (bv_unsigned sp) a RHX
               (ex_intro _ k (conj (in_or_app _ _ _ (or_intror Hk)) Hka)) Hnin ltac:(lia) Hc). }
    assert (WB : forall a, gz_blks_fp (bmapS (DState.d_blocks dX) (kS :: LBL)) [self] a ->
                   ~ GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Hw. pose proof (WK a Hw) as Ha. exact (proj2 (fresh_apart _ _ _ _ _ a RHX ltac:(rewrite AkS, SkS; lia))). }
    pose proof (cpost_drop_fresh _ _ _ _ (fun _ => False) _ _ _ _ _ _ _ _ _ INV2 WC WB) as INV3.
    rewrite <- USP in FR2.
    to_evtP.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS (option gzst) ZHooksD.G0 None d' st' _ _)).
    apply evt_done.
     
    unfold GzOpenS.gz_open_post. cbv beta iota.
    exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, m', LBL', 0, F', fc'.
    split; [reflexivity|].
    split; [exact INV3|].
    destruct FP2 as (FPa & FPb & FPc & FPd).
    destruct HIDS as (HIDF & _).
    split.
    { intros x e Hx. left. pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx. rewrite FPb. cbn [existsb].
      rewrite (proj2 (N.eqb_neq x self) Nx). cbn [orb]. rewrite EDB, (blk_lookup_cons_ne _ _ _ _ Nx). exact Hx. }
    split.
    { intros x e k Hx _ Hb. pose proof (fresh_id _ _ _ _ HIDF HAN Hx) as Nx.
      apply (BMAP_IN0 (DState.d_blocks d') LBL' x k). apply FPd.
      - intros [E|[]]. exact (Nx (eq_sym E)).
      - apply (GZ_BMAP_KEEP0 (DState.d_blocks d) LBL (DState.d_blocks dX) (kS :: LBL) x k HLR LRX).
        + pose proof (GZ_RHEAP_NODUP _ _ _ RHX) as ND. rewrite map_app in ND. exact (nodup_app_r' _ _ ND).
        + exact Hb.
        + rewrite EDB. exact (blk_lookup_cons_ne _ _ _ _ Nx).
        + right. exact (BMAP_IN0 _ _ _ _ Hb). }
    split; [reflexivity|].
    intros k Hk. rewrite FRG. exact (FXF k Hk).
  Qed.


  

  Definition tail_in (gm : gzmode) (fd pb : Z) (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : list byte)
    : list cell :=
    [CB 4 j0; CB 12 j1; CB 8 j2                                                
     ; C4 (Z_to_bv 64 (gm_mode gm)); C4 (Z_to_bv 64 fd); C8 (Z_to_bv 64 pb)    
     ; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 GZBUFSIZE); CB 16 j3                  
     ; C4 (Z_to_bv 64 (gm_direct gm)); CB 4 j4; CB 4 j5; CB 4 j6; CB 8 j7      
     ; CB 4 j8; CB 4 j9; C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm))    
     ; CB 4 j10; CB 4 j11; CB 8 j12; C4 (Z_to_bv 64 0); CB 4 j13; C8 (Z_to_bv 64 0)   

     ; CB 8 j14; CB 4 j15; CB 100 j16].                                        
   
  Definition tail_out (gm : gzmode) (fd pb start : Z)
      (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : list byte) : list cell :=
    let rd := gm_mode gm =? GZ_READ in
    [C4 (Z_to_bv 64 0); CB 12 j1; C8 (Z_to_bv 64 0)
     ; C4 (Z_to_bv 64 (if rd then GZ_READ else GZ_WRITE)); C4 (Z_to_bv 64 fd); C8 (Z_to_bv 64 pb)
     ; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 GZBUFSIZE); CB 16 j3
     ; C4 (Z_to_bv 64 (gm_direct gm))
     ; (if rd then C4 (Z_to_bv 64 (-1)) else CB 4 j4); (if rd then C4 (Z_to_bv 64 0) else CB 4 j5)
     ; C4 (Z_to_bv 64 0); (if rd then C8 (Z_to_bv 64 start) else CB 8 j7)
     ; (if rd then C4 (Z_to_bv 64 0) else CB 4 j8); C4 (Z_to_bv 64 0)
     ; C4 (Z_to_bv 64 (gm_level gm)); C4 (Z_to_bv 64 (gm_strategy gm))
     ; (if rd then CB 4 j10 else C4 (Z_to_bv 64 0)); (if rd then CB 4 j11 else C4 (Z_to_bv 64 0))
     ; C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 j13; C8 (Z_to_bv 64 0)
     ; CB 8 j14; C4 (Z_to_bv 64 0); CB 100 j16].

  Definition open_tail_stmt : Prop :=
    forall (Q : machine_state -> Prop) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 : word) (fc : bv 32) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (LBLX : list block) (fcX : bv 32) (FX : bvmap 5 word)
      (RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 S8 S9 S10 S11 T3 T4 T5 T6 : word)
      (gm : gzmode) (fd pa pb : Z) (self pblk : N) (path : list Z) (J : list byte) (ps : list cell)
      (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : list byte),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    gm_mode gm = GZ_READ \/ gm_mode gm = GZ_WRITE \/ gm_mode gm = GZ_APPEND ->
    -2^31 <= fd < 2^31 ->
    0 < pa -> pa + 248 <= bv_unsigned sp + -80 ->
    0 < pb -> pb + Z.of_nat (cells_size ps) <= bv_unsigned sp + -80 ->
    pb + Z.of_nat (cells_size ps) <= pa \/ pa + 248 <= pb ->
    length j0 = 4%nat -> length j1 = 12%nat -> length j2 = 8%nat -> length j3 = 16%nat -> length j4 = 4%nat ->
    length j5 = 4%nat -> length j6 = 4%nat -> length j7 = 8%nat -> length j8 = 4%nat -> length j9 = 4%nat ->
    length j10 = 4%nat -> length j11 = 4%nat -> length j12 = 8%nat -> length j13 = 4%nat -> length j14 = 8%nat ->
    length j15 = 4%nat -> length j16 = 100%nat ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS mX pa (tail_in gm fd pb j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16) ->
    (forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks LBLX a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    rw_cells psegsS mX pb ps -> (forall a, pb <= a < pb + Z.of_nat (cells_size ps) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    (forall (dY : DS) (m' : mem) (s' : SysState.sysS) (e' start : Z)
            (ra' t0 t1 t2 s0' a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       (dY = dX /\ s' = DslZlibS.zt_sys (DState.d_t dX) /\ e' = DslZlibS.zt_errno (DState.d_t dX)) \/ dY = dsys dX s' e' ->
       (forall t sc cf lg, GzOpenM.gz_open_tail HK0 self pblk path gm fd
                              (ZHooksS.mkGS t sc cf (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) lg)
                            = Prog.MRet (Some (gz_opened self pblk path gm fd start), ZHooksS.mkGS t sc cf s' e' lg)) ->
       0 <= start < 2^63 ->
       cpost sp tp LB LBL (fun _ => False) lo m stX dY m' LBLX fcX B ->
       rw_cells psegsS m' (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsS m' pa (tail_out gm fd pb start j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16) ->
       rw_cells psegsS m' pb ps ->
       evt psegsS Q (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' S1 (Z_to_bv 64 pa) a1 a2 a3 a4 a5
                            a6 a7 (Z_to_bv 64 31153) S3 S4 S5 (Z_to_bv 64 pa) S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         FX (Z_to_bv 64 (AddrPS.f_gz_open + 612)) fcX None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 (Z_to_bv 64 pa) (Z_to_bv 64 fd) A2
                          A3 A4 A5 A6 A7 (Z_to_bv 64 31153) S3 S4 S5 (Z_to_bv 64 pa) S7 S8 S9 S10 S11 T3 T4 T5 T6)
                       FX (Z_to_bv 64 (AddrPS.f_gz_open + 740)) fcX None mX (seg_rom psegsS)).
End GzOpenKitP.
