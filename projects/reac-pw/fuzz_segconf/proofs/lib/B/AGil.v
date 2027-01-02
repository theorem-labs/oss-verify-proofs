(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: from proofs/cgif/cgif_file_fuzzer/lib/AGil.v (file sha256 215a0f31c48c) onto omx-clap-core/fuzz_state's asan image (unstripped fuzz_state.asan, sha256 7c4afaee248b); module paths changed; its 6 image addresses moved by code-verified function pairs (8 port_addr_check 16f8a030c869 MAPS predictions, each code one re-derived by funcpair.py; 0 code pcs the tool read as sizes, by funcpair.py); no other numeral changed. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/omx-clap-core/fuzz_state/lib/A/AGil.v (donor image sha256 64b53ff86172), with its module paths changed, names TfibSyms -> SegBSyms and its addresses moved to reac-pw/fuzz_segconf's ASan-UBSan build. *)
(* Modified by Theorem Labs, 2026-10: the image-B copy (fuzz_segconf.asan-ubsan, pin c3796c0b38f3, twin 80e82127e8ca) of lib/A/AGil.v, derived mechanically (derive_y.py b7b132fb12a7; every changed numeral checked against alreloc.py a5c53bb2bed4 and against image B), with its module paths changed (lib/A to lib/B) and its addresses moved to reac-pw/fuzz_segconf's ASan+UBSan build. The comments are the A file's. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: in the slow lemmas lia is YM05.v's lf_lia_fast, which tries without the equations
   of quotients and remainders first. *)
(* The hit-k arm of the frame-generic Allocate contract (AllocG.alloc_leaf), over the interfaces AGif0n.AIface and
   AGif0n.AIfaceK: the k twin of AGik.

   Ported from proofs/cgif/cgif_file_fuzzer/lib/AFhy.v..YFjg.v and the released malloc_hitk (YFil; cgif_file's
   released malloc walk, same image) with the caller's frame made abstract: the run starts at Allocate's entry with an
   abstract caller frame and an abstract allocator relation ARX.  The case: 0 <= n <= 48 (redzone 16), can_fill cf in
   {0, 1}, and the per-thread cache of the class is inited and non-empty.  The model's tree reaches the pop through the
   interface's shape (b); the seed comes from the view (a) (AGjd / AGje); the walk is AGjg.hitk_inner (cf = 1: the
   fill; cf = 0: AGc2); the leaf's ARX and lpost come from the k post (AIfaceK.if_post_k), its frame
   clause from the k owned set (AIfaceK.if_owned_k), its path clause from AGif0n.amreal_apath_gflag. *)
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s YO0d.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK04 YA0i.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG07.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YFl1.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG00 YG0a YG01 YG04 YG03.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0f.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0n YG0d YG0s YG0q YG0h.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YB1v YB1q YF0l YF0m YF0x YFl0.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YO0a.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YB1w YE3d YFhy AGhy YFi1.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import AGhz AGi0 AGi2 YFi3.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YGAlloc.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import AGif0cgif.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import AGif0n.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import AGif2cgif.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import AGjg.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import ErrnoG.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require ErrnoApart.
(* The k path's geometry, the view lemmas and the seed, used qualified: AGj6.Kv, AGjd.vw_Hv, AGje.SEED_ok, ... *)
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require AGj6 AGjd AGje.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope Z_scope.
Set Printing Depth 50. Set Printing Width 180.
Section a. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Local Open Scope am_scope.

Section b.
Variable B : asyms.
(* The trace premise (C5): a predicate on the trace and the state (cgif: In tr (as_universe B)). *)
Variable U : list Z -> astate -> Prop.
Variable mt : Z -> list Z -> M sptr.
Variable ARX : Z -> alayout -> astate -> world tfibsegs -> (word -> option byte) -> Model -> Prop.
Variable AOX : alayout -> astate -> Z -> Prop.
Variable rpre : astate -> Z -> Prop.
Variables (nmax lmax : Z).
Variable lpost : astate -> Prop.
Variable dpost : Z -> alayout -> astate -> world tfibsegs -> list Z -> Z -> (word -> option byte) -> Prop.
Variables (mtag stag : Z).
Hypothesis IF : AIface B U mt ARX AOX rpre nmax lmax lpost dpost mtag stag.
Hypothesis IFK : AIfaceK B U mt ARX AOX rpre nmax lmax lpost dpost mtag stag.
Hypothesis TS : SegBSyms B.
Local Ltac bvne := first [cbn; lia | vm_compute; congruence | intros X; vm_compute in X; discriminate X].

(* The registers of the walk's virtual register file: the actual entry registers with a0 = n, a1 = this, a2 = the
   trace buffer (AGhy: atom 10 = n, aINST = 11, aBP = 12). *)
Definition vregs (regs : bvmap 5 word) (n inst bp : Z) : bvmap 5 word :=
regupd (regupd (regupd regs 10%bv (w64 n)) 11%bv (w64 inst)) 12%bv (w64 bp).
Lemma vregs_other : forall regs n inst bp (r : bv 5), bv_unsigned r <> 10 -> bv_unsigned r <> 11 -> bv_unsigned r <> 12 ->
getr (vregs regs n inst bp) r = getr regs r.
Proof.
intros regs n inst bp r H10 H11 H12. unfold vregs.
rewrite getr_other by (intros ->; apply H12; reflexivity).
rewrite getr_other by (intros ->; apply H11; reflexivity).
rewrite getr_other by (intros ->; apply H10; reflexivity). reflexivity.
Qed.
Lemma vregs_10 : forall regs n inst bp, getr (vregs regs n inst bp) 10%bv = w64 n.
Proof.
intros regs n inst bp. unfold vregs.
rewrite getr_other by (intros X; discriminate X). rewrite getr_other by (intros X; discriminate X).
apply getr_same. intros X; discriminate X.
Qed.
Lemma vregs_11 : forall regs n inst bp, getr (vregs regs n inst bp) 11%bv = w64 inst.
Proof.
intros regs n inst bp. unfold vregs.
rewrite getr_other by (intros X; discriminate X). apply getr_same. intros X; discriminate X.
Qed.
Lemma vregs_12 : forall regs n inst bp, getr (vregs regs n inst bp) 12%bv = w64 bp.
Proof. intros regs n inst bp. unfold vregs. apply getr_same. intros X; discriminate X. Qed.

(* can_fill of the caller's call site: 1 (malloc, realloc) or 0 (calloc). *)
Variable cf : Z.
Hypothesis Hcf01 : cf = 0 \/ cf = 1.
(* to the end of this section: YM05.v's lia that tries without the equations of quotients and remainders first *)
Local Ltac Lia.lia ::= YM05.lf_lia_fast.
Theorem ARM_HITK : forall inst so bp ly S W regs mem md n tr l off,
alloc_pre tfibsegs B U ARX rpre nmax lmax 8 1 cf inst so bp ly S W regs mem md n tr ->
0 <= n <= 48 -> st_cache_inited S = true -> pc_chunks (cache S (chunk_class n)) = l ++ [off] ->
amreal tfibsegs (mt n tr S) W (cfg_at tfibsegs 0x331a4 regs mem md)
(alloc_leaf tfibsegs B mt ARX AOX lpost TFIB_OOM inst ly S W regs mem md n tr).
Proof.
intros inst so bp ly S W regs mem md n tr l off PRE Nrange Hinited Hcache.
destruct IF as [Finst Fview Fshape Fdepot Fdaok Fpost Fowned Funinit].
destruct IFK as [Fpostk Fownedk].
destruct PRE as (HARX & HRP & Hra & Hra4096 & Hal & Hlo & Hbot & Hhi & Hpres0 & Hgp & Htp & Hr10 & Hr11 & Hr12 & Hr13 & Hr14 & Hr15 &
Hso1 & Hso2 & Hso3 & Hbp1 & Hbp2 & Hbp3 & Htrlen & PSO & PLEN & PBUF & Htr & Hn0 & Hlive).
unfold spZ, raZ, AFSTACK_G in *. rewrite (ts_tp B TS) in Htp.
pose proof (Finst _ _ _ _ _ _ HARX) as HIO. pose proof HIO as (HIO1 & HIO2 & HIO3).
(* The k sizes: redzone 16, header size NPv = max n 1. *)
pose proof (AGj6.case0_sizes n Nrange) as (L & RS & R8 & NP & FP & NS & RQ).
pose proof (AGj6.K0_facts n Nrange) as (_ & _ & NPr & _).
destruct (Fview inst ly S W mem md n l off HARX HRP ltac:(lia) FP Hinited Hcache) as (Hoff32 & HV).
apply hview_cgif in HV.
set (cl := chunk_class n) in *. set (cnt := Z.of_nat (length (l ++ [off]))) in *. set (v := off / 16) in *. set (csz := class_size cl).
assert (Hcl_class : cl = chunk_class n) by reflexivity.
assert (Hcnt_def : cnt = Z.of_nat (length (l ++ [off]))) by reflexivity.
assert (Hcsz_def : csz = class_size cl) by reflexivity.
assert (Hoff_def : off = 16 * v).
{ subst v. pose proof Hoff32 as H32. apply Z.mod_divide in H32 as [q Hq]; [|lia]. rewrite Hq.
  replace (q * 32) with ((2 * q) * 16) by lia. rewrite Z.div_mul by lia. lia. }
pose proof HV as [HLY HIMG HTSD Hcnt Hvv Hconst Hinstc Hcachec Hunw Hjunk Hchunk Hshadow].
destruct Hvv as (Hv0 & Hv2 & Hvcl).
assert (Hcl_def : cl = class_id (AGj6.R8v n + AGj6.RZ))
by (subst cl; unfold chunk_class; first [rewrite NS; reflexivity | rewrite NS, <- RS; reflexivity]).
(* The view's consequences (AGjd). *)
assert (Hcl : 1 <= cl <= 31) by (assert (1 <= cl <= 30) by (eapply AGjd.vw_cl_range; eassumption); lia).
assert (Hv : 0 <= v /\ 16 * v + 2 ^ 16 <= 2 ^ 32) by (eapply AGjd.vw_Hv; eassumption).
assert (HKpres : forall a, AGj6.Kv ly cl v <= a < AGj6.Kv ly cl v + AGj6.RZ + AGj6.R8v n -> apresent (w_H W) mem a)
by (eapply AGjd.vw_KPRES; eassumption).
assert (HSKpres : forall a, AGj6.SKv ly cl v <= a < AGj6.SKv ly cl v + (AGj6.RZ + AGj6.R8v n) / 8 -> apresent (w_H W) mem a)
by (eapply AGjd.vw_SKPRES; eassumption).
assert (HPB250 : AGj6.NPv n mod 8 <> 0 -> val_mem tfibsegs (mrestrict (w_H W) mem) (AGj6.PBv ly n cl v) 1 250)
by (eapply AGjd.vw_PB250; eassumption).
assert (JV : exists j0 j1 j2 j3 j4 jb,
val_mem tfibsegs (mrestrict (w_H W) mem) (ly_T ly + 2784) 8 j0 /\ val_mem tfibsegs (mrestrict (w_H W) mem) (ly_T ly + 2800) 8 j1 /\
val_mem tfibsegs (mrestrict (w_H W) mem) (ly_T ly + 2808) 8 j2 /\ val_mem tfibsegs (mrestrict (w_H W) mem) (ly_T ly + 2816) 8 j3 /\
val_mem tfibsegs (mrestrict (w_H W) mem) (AGj6.SSLOTv ly cl) 8 j4 /\ 0 <= jb <= 255 /\
val_mem tfibsegs (mrestrict (w_H W) mem) (AGj6.Kv ly cl v + AGj6.RZ - 15) 1 jb) by (eapply AGjd.vw_junk_values; eassumption).
destruct JV as (j0 & j1 & j2 & j3 & j4 & jb & Hj0 & Hj1 & Hj2 & Hj3 & Hj4 & Hjb & Hjb_def).
(* The walk's virtual register file. *)
set (regs0 := vregs regs n inst bp).
pose proof (lo_top ly HLY) as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
assert (Hso64 : 0 <= so < 2 ^ 64) by (unfold kHighMemEnd, kHighMemBeg in T4, T7; lia).
assert (Hbp64 : 0 <= bp < 2 ^ 64) by (unfold kHighMemEnd, kHighMemBeg in T4, T7; lia).
assert (Hinst64 : 0 <= inst < 2 ^ 64) by lia.
assert (HUo : forall r : bv 5, bv_unsigned r <> 10 -> bv_unsigned r <> 11 -> bv_unsigned r <> 12 -> getr regs r = getr regs0 r)
by (intros r H10 H11 H12; unfold regs0; symmetry; exact (vregs_other regs n inst bp r H10 H11 H12)).
assert (HU10 : getr regs 10%bv = getr regs0 11%bv) by (unfold regs0; rewrite Hr10, vregs_11; reflexivity).
assert (HU11 : getr regs 11%bv = getr regs0 10%bv) by (unfold regs0; rewrite Hr11, vregs_10; reflexivity).
assert (HU12 : getr regs 12%bv = w64 8) by exact Hr12.
assert (HU14 : getr regs 14%bv = w64 1) by exact Hr14.
assert (Hn : getr regs0 10 = w64 n) by (unfold regs0; apply vregs_10).
assert (Hi11 : getr regs0 11 = w64 inst) by (unfold regs0; apply vregs_11).
assert (R2 : getr regs0 2 = getr regs 2) by (unfold regs0; apply vregs_other; bvne).
assert (R1 : getr regs0 1 = getr regs 1) by (unfold regs0; apply vregs_other; bvne).
assert (R12 : bv_unsigned (getr regs0 12) = bp) by (unfold regs0; rewrite vregs_12; apply w64_unsigned; exact Hbp64).
assert (R13 : bv_unsigned (getr regs0 13) = so)
by (unfold regs0; rewrite (vregs_other regs n inst bp 13%bv) by bvne; rewrite Hr13; apply w64_unsigned; exact Hso64).
assert (Htp0 : getr regs0 4 = w64 TFIB_TP) by (unfold regs0; rewrite (vregs_other regs n inst bp 4%bv) by bvne; exact Htp).
assert (Hgp0 : getr regs0 3 = w64 (as_gp B)) by (unfold regs0; rewrite (vregs_other regs n inst bp 3%bv) by bvne; exact Hgp).
(* can_fill: the walk's atom 15 is 0 or 1 (AGje.SEED_ok / AGjg's Hcf). *)
assert (Hcf : getr regs0 15 = w64 0 \/ getr regs0 15 = w64 1)
by (unfold regs0; rewrite (vregs_other regs n inst bp 15%bv) by bvne; rewrite Hr15; destruct Hcf01 as [E|E]; rewrite E; [left | right]; reflexivity).
assert (Hra0 : YK0s.ret_ok (getr regs0 1)) by (rewrite R1; exact Hra).
assert (Hra40 : 4096 <= bv_unsigned (getr regs0 1)) by (rewrite R1; exact Hra4096).
assert (Hsp : ly_stk_lo ly + AFSTACK <= bv_unsigned (getr regs0 2) /\ ly_bot ly < bv_unsigned (getr regs0 2) /\
bv_unsigned (getr regs0 2) <= ly_stk_hi ly /\ bv_unsigned (getr regs0 2) mod 16 = 0) by (rewrite R2; unfold AFSTACK; repeat split; assumption).
assert (Hso : bv_unsigned (getr regs0 2) <= bv_unsigned (getr regs0 13) /\ bv_unsigned (getr regs0 13) + 16 <= ly_stk_hi ly /\
bv_unsigned (getr regs0 13) mod 8 = 0) by (rewrite R2, R13; repeat split; assumption).
assert (Hbp : bv_unsigned (getr regs0 2) <= bv_unsigned (getr regs0 12) /\ bv_unsigned (getr regs0 12) + 8 * 30 <= ly_stk_hi ly /\
bv_unsigned (getr regs0 12) mod 8 = 0) by (rewrite R2, R12; repeat split; assumption).
assert (Hinst : TFIB_IMG_LO <= bv_unsigned (getr regs0 11) /\ bv_unsigned (getr regs0 11) + 0xe60 <= 0x17e688)
by (rewrite Hi11, w64_unsigned by exact Hinst64; exact (inst_ok_img inst HIO)).
assert (Hpres00 : forall a, bv_unsigned (getr regs0 2) - AFSTACK <= a < bv_unsigned (getr regs0 2) -> apresent (w_H W) mem a)
by (rewrite R2; unfold AFSTACK; exact Hpres0).
assert (PSO0 : val_mem tfibsegs (mrestrict (w_H W) mem) (bv_unsigned (getr regs0 13)) 8 (bv_unsigned (getr regs0 12))) by (rewrite R13, R12; exact PSO).
assert (PLEN0 : val_mem tfibsegs (mrestrict (w_H W) mem) (bv_unsigned (getr regs0 13) + 8) 8 (Z.of_nat (length tr))) by (rewrite R13; exact PLEN).
assert (PBUF0 : forall i, (i < length tr)%nat -> val_mem tfibsegs (mrestrict (w_H W) mem) (bv_unsigned (getr regs0 12) + 8 * Z.of_nat i) 8 (nth i tr 0))
by (rewrite R12; exact PBUF).
(* The seed at Allocate's entry (AGje). *)
assert (SEED : st_ok tfibsegs (AGj6.E0 ly regs0 n tr cl cnt v csz j0 jb j1 j2 j3 j4) KS_1
(restrict (w_H W) (mkst regs (w64 A_Allocate) mem (seg_rom tfibsegs)))).
{ exact (@AGje.SEED_ok _ _ W ly regs0 mem n tr cl cnt v csz j0 jb j1 j2 j3 j4 Hcl Hv Hcnt Hjb Hv2 HLY HIMG Hn Htp0 Hsp Htrlen Hso Hbp Hcf
  (fun (_ : Z) (_ : word -> option byte) => True) Nrange B inst TS HV Hi11 HIO PSO0 PLEN0 Hpres00 Hcl_class Hcsz_def
  Hj0 Hj1 Hj2 Hj3 Hj4 Hjb_def regs HUo HU10 HU11 HU12 HU14). }
(* The model state at the pop: the tick. *)
set (S1 := set_nev (st_nev S + 1) S).
assert (Hcache1 : pc_chunks (cache S1 cl) = l ++ [off]) by exact Hcache.
(* The depot callee, at this allocator. *)
assert (HDEP : forall (regs1 : bvmap 5 word) (mem1 : word -> option byte) (md1 : Model) (buf : Z),
(forall x : word, AGj6.DZONE ly (bv_unsigned x) \/ CZONE ly (bv_unsigned x) -> mem1 x = mem x) ->
getr regs1 10 = Z_to_bv 64 buf -> getr regs1 11 = Z_to_bv 64 (Z.of_nat (length tr)) ->
getr regs1 3 = Z_to_bv 64 (as_gp B) -> getr regs1 4 = Z_to_bv 64 TFIB_TP -> YK0s.ret_ok (getr regs1 1) ->
(forall i, (i < length tr)%nat -> val_mem tfibsegs (mrestrict (w_H W) mem1) (buf + 8 * Z.of_nat i) 8 (nth i tr 0)) ->
buf mod 8 = 0 -> ly_stk_lo ly <= buf -> buf + 8 * 30 <= ly_stk_hi ly ->
buf + 8 * 30 <= bv_unsigned (getr regs1 2) - DEP_STK \/ bv_unsigned (getr regs1 2) <= buf ->
bv_unsigned (getr regs1 2) mod 16 = 0 -> ly_stk_lo ly <= bv_unsigned (getr regs1 2) - DEP_STK ->
bv_unsigned (getr regs1 2) <= ly_stk_hi ly ->
(forall a, bv_unsigned (getr regs1 2) - DEP_STK <= a < bv_unsigned (getr regs1 2) -> apresent (w_H W) mem1 a) ->
SRr tfibsegs W (mkCfg (mkst regs1 (Z_to_bv 64 A_StackDepotPut) mem1 (seg_rom tfibsegs)) md1)
(fun W' c' => W' = W /\ exists z regs' mem' mat,
c' = mkCfg (mkst regs' (getr regs1 1) mem' (seg_rom tfibsegs)) (with_vm_backing (m_vm_lazy md1) mat md1) /\
regs_preserved regs1 regs' /\
(forall x : word, ~ (bv_unsigned (getr regs1 2) - DEP_STK <= bv_unsigned x < bv_unsigned (getr regs1 2)) ->
~ AGj6.DZONE ly (bv_unsigned x) -> mem' x = mem1 x) /\
(forall a, apresent (w_H W) mem1 a -> apresent (w_H W) mem' a) /\
dpost inst ly S W tr z mem')).
{ intros regs1 mem1 md1 buf. exact (Fdepot inst ly S W mem md tr regs1 mem1 md1 buf HARX Htr). }
assert (HDAOK : forall z m, dpost inst ly S W tr z m -> aok S1 (KDepot tr) z) by (intros z m H; exact (Fdaok _ _ _ _ _ _ _ H)).
assert (Hmat0 : m_vm_materialized md = m_vm_materialized md) by reflexivity.
(* The walk (AGjg). *)
assert (MAIN : amreal tfibsegs (malloc_join_t stag n tr cl S1) W (cfg_at tfibsegs A_Allocate regs mem md)
(fun r W' c' => exists odd z, r = (ck_user (new_chunk cl off n), st_final S1 cl l off n tr z) /\
(odd = true <-> AGj6.NPv n mod 8 <> 0) /\
at_RETkw W ly regs0 mem md n cl cnt v jb (fun z m => dpost inst ly S W tr z m) odd z W' c')).
{ eapply hitk_inner; try first [exact SEED | exact HDEP | exact HDAOK | exact Hmat0 | eassumption].
  Unshelve. all: try first [exact (m_vm_materialized md) | exact B]. }
(* The model's steps before the pop (shape (b)). *)
assert (MAIN' : amreal tfibsegs (mt n tr S) W (cfg_at tfibsegs 0x331a4 regs mem md)
(fun r W' c' => exists odd z, r = (ck_user (new_chunk cl off n), st_final S1 cl l off n tr z) /\
(odd = true <-> AGj6.NPv n mod 8 <> 0) /\
at_RETkw W ly regs0 mem md n cl cnt v jb (fun z m => dpost inst ly S W tr z m) odd z W' c')).
{ rewrite (Fshape n tr S l off ltac:(lia) FP Hinited Hcache).
  eapply amreal_pure; [reflexivity|].
  eapply amreal_pure; [unfold mcheck; replace (n <? kMaxAllowedMalloc - kPage) with true by (symmetry; apply Z.ltb_lt; unfold kMaxAllowedMalloc, kPage; lia); reflexivity|].
  exact MAIN. }
(* The leaf. *)
eapply amreal_mono; [| exact (amreal_apath_gflag tfibsegs _ _ _ _ MAIN')].
intros r W' c' [(odd & z & -> & Hodd & HR) HPATH].
pose proof HR as HR0.
destruct HR as (-> & regs' & mem' & mat & -> & R10 & RCS & (memD & DP & PRD & EQD) & MEQF & PRS & PRW & VALS).
assert (WF : wframe W ly regs0 mem tr) by (split; [exact Hsp|]; split; [exact Htrlen|]; split; [exact Hso|]; split; [exact Hbp | exact Hpres00]).
destruct (Fpostk inst ly S W mem md n tr l off regs0 jb odd z regs' mem' mat HARX HRP ltac:(lia) Hlive Htr Nrange Hinited Hcache WF Hjb Hjb_def
  HR0 Hodd HPATH)
as [HARX' HLP].
assert (KU : sptr_addr B ly (ck_user (new_chunk cl off n)) = AGj6.Kv ly cl v + AGj6.RZ).
{ unfold new_chunk, ck_user, ck_rz. cbn [ck_beg ck_req padd]. rewrite RS.
  rewrite (AGj6.Kv_is_sptr ly cl v Hcl B off Hoff_def). unfold sptr_addr. cbn. try unfold AGj6.RZ in *. lia. }
(* The raw frame equation at Allocate's ret: from at_RETkw's memory clause (MEQF) and the k owned set (if_owned_k). *)
assert (RAW : forall x : word, ~ AOX ly S (bv_unsigned x) -> ~ ascratch B AFSTACK_G regs (bv_unsigned x) ->
  ~ (ck_user (new_chunk cl off n) <> PNull /\ sptr_addr B ly (ck_user (new_chunk cl off n)) <= bv_unsigned x <
     sptr_addr B ly (ck_user (new_chunk cl off n)) + req_size n) ->
  mem' x = mem x).
{ intros x NO NSc NE. pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
  assert (OWN : hit_writes_k ly n cl v odd (bv_unsigned x) -> False).
  { intros HW. apply NO. exact (Fownedk inst ly S W mem md n l off odd (bv_unsigned x) HARX HRP Nrange Hinited Hcache Rx (proj1 Hodd) HW). }
  apply MEQF.
  - intros Hw. unfold ImgBaseAG.K6.WIN in Hw. destruct Hw as [Hs|Hw].
    + apply NSc. unfold ascratch. left. unfold spZ, AFSTACK_G. rewrite <- R2. unfold ImgBaseAG.AFSTACK in Hs. exact Hs.
    + apply OWN. unfold hit_writes_k. destruct Hw as [Hw|[Hw|Hw]]; [left; exact Hw | right; left; exact Hw | right; right; left; exact Hw].
  - intros Hd. apply OWN. unfold hit_writes_k. right; right; right; left; exact Hd.
  - intros Hu. apply NE. split; [unfold new_chunk, ck_user, padd; cbn; discriminate|]. rewrite KU, RQ. exact Hu.
  - intros Hs. apply OWN. unfold hit_writes_k. right; right; right; right; exact Hs. }
exists ly, regs', mem', (with_vm_backing (m_vm_lazy md) mat md).
split. { unfold cfg_at, raZ, w64. rewrite R1, Z_to_bv_bv_unsigned. reflexivity. }
split.
{ split; [exact HARX'|]. split; [apply layout_le_refl|]. split; [apply wle_refl|].
split.
{ intros r Hr. assert (HrZ : bv_unsigned (Z_to_bv 5 r) = r).
  { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 5) with 32. unfold acallee_saved in Hr. apply Z.mod_small. lia. }
  rewrite <- (vregs_other regs n inst bp (Z_to_bv 5 r)) by (rewrite HrZ; unfold acallee_saved in Hr; lia). fold regs0.
  apply RCS. unfold acallee_saved in Hr.
  assert (H18 : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/ r = 25 \/ r = 26 \/ r = 27) by lia.
  clear - H18.
  assert (E5 : forall k : Z, 0 <= k < 32 -> forall b : bv 5, bv_unsigned b = k -> Z_to_bv 5 k = b) by (intros k Hk b Hb; apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 5) with 32; rewrite Z.mod_small by lia; symmetry; exact Hb).
  destruct H18 as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]];
  [ rewrite (E5 2 ltac:(lia) 2%bv eq_refl) | rewrite (E5 3 ltac:(lia) 3%bv eq_refl) | rewrite (E5 4 ltac:(lia) 4%bv eq_refl)
  | rewrite (E5 8 ltac:(lia) 8%bv eq_refl) | rewrite (E5 9 ltac:(lia) 9%bv eq_refl) | rewrite (E5 18 ltac:(lia) 18%bv eq_refl)
  | rewrite (E5 19 ltac:(lia) 19%bv eq_refl) | rewrite (E5 20 ltac:(lia) 20%bv eq_refl) | rewrite (E5 21 ltac:(lia) 21%bv eq_refl)
  | rewrite (E5 22 ltac:(lia) 22%bv eq_refl) | rewrite (E5 23 ltac:(lia) 23%bv eq_refl) | rewrite (E5 24 ltac:(lia) 24%bv eq_refl)
  | rewrite (E5 25 ltac:(lia) 25%bv eq_refl) | rewrite (E5 26 ltac:(lia) 26%bv eq_refl) | rewrite (E5 27 ltac:(lia) 27%bv eq_refl) ];
  cbn [In]; tauto. }
split. { unfold same_io. destruct md; cbn; repeat split; reflexivity. }
split.
{ intros a Ra NO NO' NSc NE. apply aview_same. apply RAW; rewrite unsigned_lit_small by exact Ra; [exact NO | exact NSc | exact NE]. }
split.
{ intros x NO NO' NSc NE. exact (RAW x NO NSc NE). }
intros a Ha. unfold spZ, AFSTACK_G in Ha. rewrite <- R2 in Ha. unfold ImgBaseAG.AFSTACK in PRS. exact (PRS a Ha). }
split. { cbn [fst]. rewrite R10, KU. reflexivity. }
split; [exact HLP|].
split; [exact HPATH|].
cbn [fst]. unfold new_chunk, ck_user, padd. cbn. intros X; discriminate X.
Qed.
(* ERRNO-KEPT: errno's 4 bytes lie outside at_RETkw's raw frame (the WIN windows, the depot zone, the new block and
   its shadow) at any layout and stack pointer in that layout's stack.  From a Theorem Labs lane's ErrnoApart
   image Props (discharged once per image in ErrnoApartcgif). *)
Hypothesis EAI : ErrnoApart.errno_in_img.
Hypothesis EAS : ErrnoApart.errno_apart_shadow_ag.
Hypothesis EAD : ErrnoApart.errno_apart_dzone_ag.
Lemma EA_K : forall (ly1 : alayout) (regs1 : bvmap 5 word) (n1 cl1 v1 : Z) (odd : bool) (i : Z),
  layout_ok ly1 -> img_cover ly1 -> ly_stk_lo ly1 + AFSTACK <= bv_unsigned (getr regs1 2) -> bv_unsigned (getr regs1 2) <= ly_stk_hi ly1 ->
  0 <= n1 <= 48 -> 1 <= cl1 <= 31 -> 0 <= v1 -> 0 <= i < 4 ->
  ~ AGj6.WIN ly1 regs1 n1 cl1 v1 odd (as_errno B + i) /\ ~ ImgBaseAG.ag_dzone ly1 (as_errno B + i) /\
  ~ (AGj6.Kv ly1 cl1 v1 + AGj6.RZ <= as_errno B + i < AGj6.Kv ly1 cl1 v1 + AGj6.RZ + AGj6.NPv n1) /\
  ~ (AGj6.SUv ly1 cl1 v1 <= as_errno B + i < AGj6.SUv ly1 cl1 v1 + AGj6.N8D n1 / 8).
Proof.
intros ly1 regs1 n1 cl1 v1 odd i LY1 IMG1 Lo1 Hi1 Nr Hc Hv Hi.
assert (Hk : 0 <= cl1 < kNumClasses) by (unfold kNumClasses; lia).
split; [intros X; apply (ErrnoApart.errno_apart_win_k EAI EAS B ly1 regs1 n1 cl1 v1 odd (as_errno B + i) TS LY1 IMG1
  ltac:(unfold ImgBaseAG.AFSTACK; unfold AFSTACK in Lo1; lia) Hk Hv X); lia|].
split; [intros X; apply (EAD B ly1 (as_errno B + i) TS LY1 IMG1 X); lia|].
split; [intros X; apply (ErrnoApart.errno_apart_blk_k EAI B ly1 n1 cl1 v1 (as_errno B + i) TS LY1 IMG1 ltac:(lia) Hv X); lia|].
intros X; apply (ErrnoApart.errno_apart_shd_k EAS B ly1 n1 cl1 v1 (as_errno B + i) TS LY1 ltac:(lia) Hv X); lia.
Qed.
(* ERRNO-KEPT twin of ARM_HITK (ErrnoG.alloc_leaf_e). *)
Theorem ARM_HITK_e : forall inst so bp ly S W regs mem md n tr l off,
alloc_pre tfibsegs B U ARX rpre nmax lmax 8 1 cf inst so bp ly S W regs mem md n tr ->
0 <= n <= 48 -> st_cache_inited S = true -> pc_chunks (cache S (chunk_class n)) = l ++ [off] ->
amreal tfibsegs (mt n tr S) W (cfg_at tfibsegs 0x331a4 regs mem md)
(ErrnoG.alloc_leaf_e tfibsegs B mt ARX AOX lpost TFIB_OOM inst ly S W regs mem md n tr).
Proof.
intros inst so bp ly S W regs mem md n tr l off PRE Nrange Hinited Hcache.
destruct IF as [Finst Fview Fshape Fdepot Fdaok Fpost Fowned Funinit].
destruct IFK as [Fpostk Fownedk].
destruct PRE as (HARX & HRP & Hra & Hra4096 & Hal & Hlo & Hbot & Hhi & Hpres0 & Hgp & Htp & Hr10 & Hr11 & Hr12 & Hr13 & Hr14 & Hr15 &
Hso1 & Hso2 & Hso3 & Hbp1 & Hbp2 & Hbp3 & Htrlen & PSO & PLEN & PBUF & Htr & Hn0 & Hlive).
unfold spZ, raZ, AFSTACK_G in *. rewrite (ts_tp B TS) in Htp.
pose proof (Finst _ _ _ _ _ _ HARX) as HIO. pose proof HIO as (HIO1 & HIO2 & HIO3).
(* The k sizes: redzone 16, header size NPv = max n 1. *)
pose proof (AGj6.case0_sizes n Nrange) as (L & RS & R8 & NP & FP & NS & RQ).
pose proof (AGj6.K0_facts n Nrange) as (_ & _ & NPr & _).
destruct (Fview inst ly S W mem md n l off HARX HRP ltac:(lia) FP Hinited Hcache) as (Hoff32 & HV).
apply hview_cgif in HV.
set (cl := chunk_class n) in *. set (cnt := Z.of_nat (length (l ++ [off]))) in *. set (v := off / 16) in *. set (csz := class_size cl).
assert (Hcl_class : cl = chunk_class n) by reflexivity.
assert (Hcnt_def : cnt = Z.of_nat (length (l ++ [off]))) by reflexivity.
assert (Hcsz_def : csz = class_size cl) by reflexivity.
assert (Hoff_def : off = 16 * v).
{ subst v. pose proof Hoff32 as H32. apply Z.mod_divide in H32 as [q Hq]; [|lia]. rewrite Hq.
  replace (q * 32) with ((2 * q) * 16) by lia. rewrite Z.div_mul by lia. lia. }
pose proof HV as [HLY HIMG HTSD Hcnt Hvv Hconst Hinstc Hcachec Hunw Hjunk Hchunk Hshadow].
destruct Hvv as (Hv0 & Hv2 & Hvcl).
assert (Hcl_def : cl = class_id (AGj6.R8v n + AGj6.RZ))
by (subst cl; unfold chunk_class; first [rewrite NS; reflexivity | rewrite NS, <- RS; reflexivity]).
(* The view's consequences (AGjd). *)
assert (Hcl : 1 <= cl <= 31) by (assert (1 <= cl <= 30) by (eapply AGjd.vw_cl_range; eassumption); lia).
assert (Hv : 0 <= v /\ 16 * v + 2 ^ 16 <= 2 ^ 32) by (eapply AGjd.vw_Hv; eassumption).
assert (HKpres : forall a, AGj6.Kv ly cl v <= a < AGj6.Kv ly cl v + AGj6.RZ + AGj6.R8v n -> apresent (w_H W) mem a)
by (eapply AGjd.vw_KPRES; eassumption).
assert (HSKpres : forall a, AGj6.SKv ly cl v <= a < AGj6.SKv ly cl v + (AGj6.RZ + AGj6.R8v n) / 8 -> apresent (w_H W) mem a)
by (eapply AGjd.vw_SKPRES; eassumption).
assert (HPB250 : AGj6.NPv n mod 8 <> 0 -> val_mem tfibsegs (mrestrict (w_H W) mem) (AGj6.PBv ly n cl v) 1 250)
by (eapply AGjd.vw_PB250; eassumption).
assert (JV : exists j0 j1 j2 j3 j4 jb,
val_mem tfibsegs (mrestrict (w_H W) mem) (ly_T ly + 2784) 8 j0 /\ val_mem tfibsegs (mrestrict (w_H W) mem) (ly_T ly + 2800) 8 j1 /\
val_mem tfibsegs (mrestrict (w_H W) mem) (ly_T ly + 2808) 8 j2 /\ val_mem tfibsegs (mrestrict (w_H W) mem) (ly_T ly + 2816) 8 j3 /\
val_mem tfibsegs (mrestrict (w_H W) mem) (AGj6.SSLOTv ly cl) 8 j4 /\ 0 <= jb <= 255 /\
val_mem tfibsegs (mrestrict (w_H W) mem) (AGj6.Kv ly cl v + AGj6.RZ - 15) 1 jb) by (eapply AGjd.vw_junk_values; eassumption).
destruct JV as (j0 & j1 & j2 & j3 & j4 & jb & Hj0 & Hj1 & Hj2 & Hj3 & Hj4 & Hjb & Hjb_def).
(* The walk's virtual register file. *)
set (regs0 := vregs regs n inst bp).
pose proof (lo_top ly HLY) as (T1 & T2 & T3 & T4 & T5 & T6 & T7).
assert (Hso64 : 0 <= so < 2 ^ 64) by (unfold kHighMemEnd, kHighMemBeg in T4, T7; lia).
assert (Hbp64 : 0 <= bp < 2 ^ 64) by (unfold kHighMemEnd, kHighMemBeg in T4, T7; lia).
assert (Hinst64 : 0 <= inst < 2 ^ 64) by lia.
assert (HUo : forall r : bv 5, bv_unsigned r <> 10 -> bv_unsigned r <> 11 -> bv_unsigned r <> 12 -> getr regs r = getr regs0 r)
by (intros r H10 H11 H12; unfold regs0; symmetry; exact (vregs_other regs n inst bp r H10 H11 H12)).
assert (HU10 : getr regs 10%bv = getr regs0 11%bv) by (unfold regs0; rewrite Hr10, vregs_11; reflexivity).
assert (HU11 : getr regs 11%bv = getr regs0 10%bv) by (unfold regs0; rewrite Hr11, vregs_10; reflexivity).
assert (HU12 : getr regs 12%bv = w64 8) by exact Hr12.
assert (HU14 : getr regs 14%bv = w64 1) by exact Hr14.
assert (Hn : getr regs0 10 = w64 n) by (unfold regs0; apply vregs_10).
assert (Hi11 : getr regs0 11 = w64 inst) by (unfold regs0; apply vregs_11).
assert (R2 : getr regs0 2 = getr regs 2) by (unfold regs0; apply vregs_other; bvne).
assert (R1 : getr regs0 1 = getr regs 1) by (unfold regs0; apply vregs_other; bvne).
assert (R12 : bv_unsigned (getr regs0 12) = bp) by (unfold regs0; rewrite vregs_12; apply w64_unsigned; exact Hbp64).
assert (R13 : bv_unsigned (getr regs0 13) = so)
by (unfold regs0; rewrite (vregs_other regs n inst bp 13%bv) by bvne; rewrite Hr13; apply w64_unsigned; exact Hso64).
assert (Htp0 : getr regs0 4 = w64 TFIB_TP) by (unfold regs0; rewrite (vregs_other regs n inst bp 4%bv) by bvne; exact Htp).
assert (Hgp0 : getr regs0 3 = w64 (as_gp B)) by (unfold regs0; rewrite (vregs_other regs n inst bp 3%bv) by bvne; exact Hgp).
(* can_fill: the walk's atom 15 is 0 or 1 (AGje.SEED_ok / AGjg's Hcf). *)
assert (Hcf : getr regs0 15 = w64 0 \/ getr regs0 15 = w64 1)
by (unfold regs0; rewrite (vregs_other regs n inst bp 15%bv) by bvne; rewrite Hr15; destruct Hcf01 as [E|E]; rewrite E; [left | right]; reflexivity).
assert (Hra0 : YK0s.ret_ok (getr regs0 1)) by (rewrite R1; exact Hra).
assert (Hra40 : 4096 <= bv_unsigned (getr regs0 1)) by (rewrite R1; exact Hra4096).
assert (Hsp : ly_stk_lo ly + AFSTACK <= bv_unsigned (getr regs0 2) /\ ly_bot ly < bv_unsigned (getr regs0 2) /\
bv_unsigned (getr regs0 2) <= ly_stk_hi ly /\ bv_unsigned (getr regs0 2) mod 16 = 0) by (rewrite R2; unfold AFSTACK; repeat split; assumption).
assert (Hso : bv_unsigned (getr regs0 2) <= bv_unsigned (getr regs0 13) /\ bv_unsigned (getr regs0 13) + 16 <= ly_stk_hi ly /\
bv_unsigned (getr regs0 13) mod 8 = 0) by (rewrite R2, R13; repeat split; assumption).
assert (Hbp : bv_unsigned (getr regs0 2) <= bv_unsigned (getr regs0 12) /\ bv_unsigned (getr regs0 12) + 8 * 30 <= ly_stk_hi ly /\
bv_unsigned (getr regs0 12) mod 8 = 0) by (rewrite R2, R12; repeat split; assumption).
assert (Hinst : TFIB_IMG_LO <= bv_unsigned (getr regs0 11) /\ bv_unsigned (getr regs0 11) + 0xe60 <= 0x17e688)
by (rewrite Hi11, w64_unsigned by exact Hinst64; exact (inst_ok_img inst HIO)).
assert (Hpres00 : forall a, bv_unsigned (getr regs0 2) - AFSTACK <= a < bv_unsigned (getr regs0 2) -> apresent (w_H W) mem a)
by (rewrite R2; unfold AFSTACK; exact Hpres0).
assert (PSO0 : val_mem tfibsegs (mrestrict (w_H W) mem) (bv_unsigned (getr regs0 13)) 8 (bv_unsigned (getr regs0 12))) by (rewrite R13, R12; exact PSO).
assert (PLEN0 : val_mem tfibsegs (mrestrict (w_H W) mem) (bv_unsigned (getr regs0 13) + 8) 8 (Z.of_nat (length tr))) by (rewrite R13; exact PLEN).
assert (PBUF0 : forall i, (i < length tr)%nat -> val_mem tfibsegs (mrestrict (w_H W) mem) (bv_unsigned (getr regs0 12) + 8 * Z.of_nat i) 8 (nth i tr 0))
by (rewrite R12; exact PBUF).
(* The seed at Allocate's entry (AGje). *)
assert (SEED : st_ok tfibsegs (AGj6.E0 ly regs0 n tr cl cnt v csz j0 jb j1 j2 j3 j4) KS_1
(restrict (w_H W) (mkst regs (w64 A_Allocate) mem (seg_rom tfibsegs)))).
{ exact (@AGje.SEED_ok _ _ W ly regs0 mem n tr cl cnt v csz j0 jb j1 j2 j3 j4 Hcl Hv Hcnt Hjb Hv2 HLY HIMG Hn Htp0 Hsp Htrlen Hso Hbp Hcf
  (fun (_ : Z) (_ : word -> option byte) => True) Nrange B inst TS HV Hi11 HIO PSO0 PLEN0 Hpres00 Hcl_class Hcsz_def
  Hj0 Hj1 Hj2 Hj3 Hj4 Hjb_def regs HUo HU10 HU11 HU12 HU14). }
(* The model state at the pop: the tick. *)
set (S1 := set_nev (st_nev S + 1) S).
assert (Hcache1 : pc_chunks (cache S1 cl) = l ++ [off]) by exact Hcache.
(* The depot callee, at this allocator. *)
assert (HDEP : forall (regs1 : bvmap 5 word) (mem1 : word -> option byte) (md1 : Model) (buf : Z),
(forall x : word, AGj6.DZONE ly (bv_unsigned x) \/ CZONE ly (bv_unsigned x) -> mem1 x = mem x) ->
getr regs1 10 = Z_to_bv 64 buf -> getr regs1 11 = Z_to_bv 64 (Z.of_nat (length tr)) ->
getr regs1 3 = Z_to_bv 64 (as_gp B) -> getr regs1 4 = Z_to_bv 64 TFIB_TP -> YK0s.ret_ok (getr regs1 1) ->
(forall i, (i < length tr)%nat -> val_mem tfibsegs (mrestrict (w_H W) mem1) (buf + 8 * Z.of_nat i) 8 (nth i tr 0)) ->
buf mod 8 = 0 -> ly_stk_lo ly <= buf -> buf + 8 * 30 <= ly_stk_hi ly ->
buf + 8 * 30 <= bv_unsigned (getr regs1 2) - DEP_STK \/ bv_unsigned (getr regs1 2) <= buf ->
bv_unsigned (getr regs1 2) mod 16 = 0 -> ly_stk_lo ly <= bv_unsigned (getr regs1 2) - DEP_STK ->
bv_unsigned (getr regs1 2) <= ly_stk_hi ly ->
(forall a, bv_unsigned (getr regs1 2) - DEP_STK <= a < bv_unsigned (getr regs1 2) -> apresent (w_H W) mem1 a) ->
SRr tfibsegs W (mkCfg (mkst regs1 (Z_to_bv 64 A_StackDepotPut) mem1 (seg_rom tfibsegs)) md1)
(fun W' c' => W' = W /\ exists z regs' mem' mat,
c' = mkCfg (mkst regs' (getr regs1 1) mem' (seg_rom tfibsegs)) (with_vm_backing (m_vm_lazy md1) mat md1) /\
regs_preserved regs1 regs' /\
(forall x : word, ~ (bv_unsigned (getr regs1 2) - DEP_STK <= bv_unsigned x < bv_unsigned (getr regs1 2)) ->
~ AGj6.DZONE ly (bv_unsigned x) -> mem' x = mem1 x) /\
(forall a, apresent (w_H W) mem1 a -> apresent (w_H W) mem' a) /\
dpost inst ly S W tr z mem')).
{ intros regs1 mem1 md1 buf. exact (Fdepot inst ly S W mem md tr regs1 mem1 md1 buf HARX Htr). }
assert (HDAOK : forall z m, dpost inst ly S W tr z m -> aok S1 (KDepot tr) z) by (intros z m H; exact (Fdaok _ _ _ _ _ _ _ H)).
assert (Hmat0 : m_vm_materialized md = m_vm_materialized md) by reflexivity.
(* The walk (AGjg). *)
assert (MAIN : amreal tfibsegs (malloc_join_t stag n tr cl S1) W (cfg_at tfibsegs A_Allocate regs mem md)
(fun r W' c' => exists odd z, r = (ck_user (new_chunk cl off n), st_final S1 cl l off n tr z) /\
(odd = true <-> AGj6.NPv n mod 8 <> 0) /\
at_RETkw W ly regs0 mem md n cl cnt v jb (fun z m => dpost inst ly S W tr z m) odd z W' c')).
{ eapply hitk_inner; try first [exact SEED | exact HDEP | exact HDAOK | exact Hmat0 | eassumption].
  Unshelve. all: try first [exact (m_vm_materialized md) | exact B]. }
(* The model's steps before the pop (shape (b)). *)
assert (MAIN' : amreal tfibsegs (mt n tr S) W (cfg_at tfibsegs 0x331a4 regs mem md)
(fun r W' c' => exists odd z, r = (ck_user (new_chunk cl off n), st_final S1 cl l off n tr z) /\
(odd = true <-> AGj6.NPv n mod 8 <> 0) /\
at_RETkw W ly regs0 mem md n cl cnt v jb (fun z m => dpost inst ly S W tr z m) odd z W' c')).
{ rewrite (Fshape n tr S l off ltac:(lia) FP Hinited Hcache).
  eapply amreal_pure; [reflexivity|].
  eapply amreal_pure; [unfold mcheck; replace (n <? kMaxAllowedMalloc - kPage) with true by (symmetry; apply Z.ltb_lt; unfold kMaxAllowedMalloc, kPage; lia); reflexivity|].
  exact MAIN. }
(* The leaf. *)
eapply amreal_mono; [| exact (amreal_apath_gflag tfibsegs _ _ _ _ MAIN')].
intros r W' c' [(odd & z & -> & Hodd & HR) HPATH].
pose proof HR as HR0.
destruct HR as (-> & regs' & mem' & mat & -> & R10 & RCS & (memD & DP & PRD & EQD) & MEQF & PRS & PRW & VALS).
assert (WF : wframe W ly regs0 mem tr) by (split; [exact Hsp|]; split; [exact Htrlen|]; split; [exact Hso|]; split; [exact Hbp | exact Hpres00]).
destruct (Fpostk inst ly S W mem md n tr l off regs0 jb odd z regs' mem' mat HARX HRP ltac:(lia) Hlive Htr Nrange Hinited Hcache WF Hjb Hjb_def
  HR0 Hodd HPATH)
as [HARX' HLP].
assert (KU : sptr_addr B ly (ck_user (new_chunk cl off n)) = AGj6.Kv ly cl v + AGj6.RZ).
{ unfold new_chunk, ck_user, ck_rz. cbn [ck_beg ck_req padd]. rewrite RS.
  rewrite (AGj6.Kv_is_sptr ly cl v Hcl B off Hoff_def). unfold sptr_addr. cbn. try unfold AGj6.RZ in *. lia. }
(* The raw frame equation at Allocate's ret: from at_RETkw's memory clause (MEQF) and the k owned set (if_owned_k). *)
assert (RAW : forall x : word, ~ AOX ly S (bv_unsigned x) -> ~ ascratch B AFSTACK_G regs (bv_unsigned x) ->
  ~ (ck_user (new_chunk cl off n) <> PNull /\ sptr_addr B ly (ck_user (new_chunk cl off n)) <= bv_unsigned x <
     sptr_addr B ly (ck_user (new_chunk cl off n)) + req_size n) ->
  mem' x = mem x).
{ intros x NO NSc NE. pose proof (bv_unsigned_in_range 64 x) as Rx. change (bv_modulus 64) with (2 ^ 64) in Rx.
  assert (OWN : hit_writes_k ly n cl v odd (bv_unsigned x) -> False).
  { intros HW. apply NO. exact (Fownedk inst ly S W mem md n l off odd (bv_unsigned x) HARX HRP Nrange Hinited Hcache Rx (proj1 Hodd) HW). }
  apply MEQF.
  - intros Hw. unfold ImgBaseAG.K6.WIN in Hw. destruct Hw as [Hs|Hw].
    + apply NSc. unfold ascratch. left. unfold spZ, AFSTACK_G. rewrite <- R2. unfold ImgBaseAG.AFSTACK in Hs. exact Hs.
    + apply OWN. unfold hit_writes_k. destruct Hw as [Hw|[Hw|Hw]]; [left; exact Hw | right; left; exact Hw | right; right; left; exact Hw].
  - intros Hd. apply OWN. unfold hit_writes_k. right; right; right; left; exact Hd.
  - intros Hu. apply NE. split; [unfold new_chunk, ck_user, padd; cbn; discriminate|]. rewrite KU, RQ. exact Hu.
  - intros Hs. apply OWN. unfold hit_writes_k. right; right; right; right; exact Hs. }
exists ly, regs', mem', (with_vm_backing (m_vm_lazy md) mat md).
split. { unfold cfg_at, raZ, w64. rewrite R1, Z_to_bv_bv_unsigned. reflexivity. }
split.
{ split; [exact HARX'|]. split; [apply layout_le_refl|]. split; [apply wle_refl|].
split.
{ intros r Hr. assert (HrZ : bv_unsigned (Z_to_bv 5 r) = r).
  { rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 5) with 32. unfold acallee_saved in Hr. apply Z.mod_small. lia. }
  rewrite <- (vregs_other regs n inst bp (Z_to_bv 5 r)) by (rewrite HrZ; unfold acallee_saved in Hr; lia). fold regs0.
  apply RCS. unfold acallee_saved in Hr.
  assert (H18 : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/ r = 24 \/ r = 25 \/ r = 26 \/ r = 27) by lia.
  clear - H18.
  assert (E5 : forall k : Z, 0 <= k < 32 -> forall b : bv 5, bv_unsigned b = k -> Z_to_bv 5 k = b) by (intros k Hk b Hb; apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 5) with 32; rewrite Z.mod_small by lia; symmetry; exact Hb).
  destruct H18 as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]];
  [ rewrite (E5 2 ltac:(lia) 2%bv eq_refl) | rewrite (E5 3 ltac:(lia) 3%bv eq_refl) | rewrite (E5 4 ltac:(lia) 4%bv eq_refl)
  | rewrite (E5 8 ltac:(lia) 8%bv eq_refl) | rewrite (E5 9 ltac:(lia) 9%bv eq_refl) | rewrite (E5 18 ltac:(lia) 18%bv eq_refl)
  | rewrite (E5 19 ltac:(lia) 19%bv eq_refl) | rewrite (E5 20 ltac:(lia) 20%bv eq_refl) | rewrite (E5 21 ltac:(lia) 21%bv eq_refl)
  | rewrite (E5 22 ltac:(lia) 22%bv eq_refl) | rewrite (E5 23 ltac:(lia) 23%bv eq_refl) | rewrite (E5 24 ltac:(lia) 24%bv eq_refl)
  | rewrite (E5 25 ltac:(lia) 25%bv eq_refl) | rewrite (E5 26 ltac:(lia) 26%bv eq_refl) | rewrite (E5 27 ltac:(lia) 27%bv eq_refl) ];
  cbn [In]; tauto. }
split. { unfold same_io. destruct md; cbn; repeat split; reflexivity. }
split.
{ intros a Ra NO NO' NSc NE. apply aview_same. apply RAW; rewrite unsigned_lit_small by exact Ra; [exact NO | exact NSc | exact NE]. }
split.
{ intros x NO NO' NSc NE. exact (RAW x NO NSc NE). }
intros a Ha. unfold spZ, AFSTACK_G in Ha. rewrite <- R2 in Ha. unfold ImgBaseAG.AFSTACK in PRS. exact (PRS a Ha). }
(* errno kept: at_RETkw's raw frame (MEQF) at errno's bytes, which lie outside its windows (EA_K). *)
split.
{ intros _ i Hi. pose proof Hsp as (Lo0 & _ & Hi0 & _).
  pose proof (EA_K ly regs0 n cl v odd i HLY HIMG Lo0 Hi0 Nrange Hcl (proj1 Hv) Hi) as (N1 & N2 & N3 & N4).
  assert (RE : 0 <= as_errno B + i < 2 ^ 64) by (rewrite (ts_errno B TS); unfold TFIB_ERRNO; lia).
  assert (UX : bv_unsigned (w64 (as_errno B + i)) = as_errno B + i) by (unfold w64; apply unsigned_lit_small; exact RE).
  apply MEQF; rewrite UX; assumption. }
split. { cbn [fst]. rewrite R10, KU. reflexivity. }
split; [exact HLP|].
split; [exact HPATH|].
cbn [fst]. unfold new_chunk, ck_user, padd. cbn. intros X; discriminate X.
Qed.
End b.
End a.
