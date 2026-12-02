(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate AMallocS to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AMallocS.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 StepF SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import APoisonR_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepExt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepExt2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import APrimFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecModel. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecStore. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_apoison. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_ammap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_aalloc1. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_amalloc_icpt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_amalloc_preS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_alarge. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_acallocS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_amalloc_tailS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_amalloc_arep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import FrameShA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import OldShims.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ImgShKeepFrameSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Section CANSEC1. Context {rc : runConstT}.
 
Local Lemma ablk_int : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrAS.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= AddrAS.img_lo + k * 18446744073709551616 /\ AddrAS.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
 
Local Lemma ablk_shad_int : forall a ms, ablk a (a + ms) -> a mod 8 = 0 -> 0 <= ms ->
  exists k, 0 <= k <= 1 /\ a + ms <= shad a + k * 18446744073709551616 /\ shad a + ms / 8 + 8 <= a + (1 - k) * 18446744073709551616
            /\ (addr! (shad AddrAS.img_hi)) <= shad a /\ shad a + ms / 8 <= 17594333495296.
Proof.
  intros a ms H A8 M0. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. rewrite !Shadow.shad_div. unfold AsanEmbed.ASHOFF.
  destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; Z.div_mod_to_equations; lia.
Qed.
Local Lemma aobj_int : forall a n, aobj a n -> AddrAS.img_lo <= n ->
  AddrAS.img_hi <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= AddrAS.img_lo + j * 18446744073709551616 /\ AddrAS.img_hi * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.
 
Local Ltac dlia := repeat match goal with |- _ /\ _ => split end; first [exact I | lia].
Lemma premap_of_rt' : forall L m, arep_rt L m -> arep_rt2 m -> arep_rt3 m -> premap_cells m.
Proof.
  intros L m RT RT2 RT3.
  destruct RT3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R11 & R12 & R13 & R14 & R15 & R16 & R17 & _).
  destruct RT2 as (_ & Q2 & _).
  pose proof R11 as R11a. rw_split R11a 1%nat R11h R11t.
  unfold premap_cells. split; [exact R11h|]. split; [exact R13|]. split; [exact Q2|].
  split; [apply premap_word_212a00; exact R14|]. split; [apply premap_word_212a18; exact R15|]. split; [exact R16| exact R17].
Qed.
Lemma poison_cells_of_rt' : forall L m, arep_rt L m -> poison_cells m.
Proof.
  intros L m RT.
  destruct RT as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                  & R19 & R20 & R21 & R22 & R23 & R24 & R25 & R26 & R27 & R28).
  unfold poison_cells. repeat lazymatch goal with |- _ /\ _ => split end; assumption.
Qed.

Lemma Z_to_bv8_bv_unsigned : forall (b : byte), Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Section S.
Variable DI : ADepotIface.
Variables (AQ : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Hypothesis HL : ahole_laws (AH DI AQ ASEC_of AFK).
Hypothesis PR : poison_remap_stmt.
Variable CI : list (Z * Z).


  Hypothesis CI_OK : Forall (fun iv => AddrAS.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
    /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
    /\ (snd iv <= AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAS.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
    /\ (snd iv <= AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI.
Hypothesis CI_OK2 : Forall (fun iv => snd iv <= AINSTANCE \/ AINSTANCE + 728 <= fst iv) CI.

   
  Local Lemma amalloc_sec_post :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (F : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (n lo : Z),
    forall (tr : list Z),
    forall (RESV : list (prod Z Z)),
    forall (PRIM : @eq bool (is_primary n) false),
    forall (ALO : @alayout_ok rc L),
    forall (RNG' : footprint),
    forall (RIMG : rng RNG' 65536 (Z.sub AddrAS.img_hi 65536)),
    forall (RT4 : rng RNG (al_t L) 4096),
    forall (RCTX : rng RNG (al_ctx L) 65536),
    forall (RNO : rng RNG (al_nodes L) 1048576),
    forall (RSTO : rng RNG (al_store L) 8388608),
    forall (RRI : rng RNG (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA),
    forall (RFK : rng RNG (al_fake L) 11571200),
    forall (RSFK : rng RNG (shad (al_fake L)) (shlen 11571200)),
    forall (RDTLS : rng RNG (al_dtls L) 4096),
    forall (RCLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), let r := get_cls st c in and (rng RNG (aregion L c) (c_mapped_user r)) (and (rng RNG (shad (aregion L c)) (shlen (c_mapped_user r))) (and (rng RNG (afreearr L c) (c_mapped_free_array r)) (rng RNG (shad (afreearr L c)) (shlen (c_mapped_free_array r)))))),
    forall (RPA : rng RNG (al_ptr_array L) (Z.mul 8 (a_nres st))),
    forall (RSECS : RSEC (sec_chunks_of st) RNG),
    forall (RPSH : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), rng RNG (Z.sub (shad (aregion L c)) 4096) (Z.add (shlen UWIN) 4096)),
    forall (X : aconc),
    forall (AR : @AREP rc (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : ah_fake (@AH rc DI AQ (@ASEC_of rc) AFK) L LB m),
    forall (MI : mem_inv asegs m),
    forall (ST : stk asegs m lo (@bv_unsigned 64 sp)),
    forall (BOT : Z.le (Z.add (@ATOP rc) 4096) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) AMALLOC_STACK)),
    forall (TP : @eq (bv 64) tp (Z_to_bv 64 ATP)),
    forall (Ha0 : @eq (bv 64) a0 (Z_to_bv 64 n)),
    forall (NR : and (Z.le 1 n) (Z.le n AREQMAX)),
    forall (AUNW : aunw m L RNG lo AMALLOC_PC sp s0 ra tr),
    forall (S0NE : not (@eq Z (@bv_unsigned 64 s0) (Z.add (@bv_unsigned 64 sp) 8))),
    forall (RA4 : Z.le 4096 (@bv_unsigned 64 ra)),
    forall (RANE : not (@eq Z (@bv_unsigned 64 ra) AMALLOC_PC)),
    forall (SP16 : @eq Z (Z.modulo (@bv_unsigned 64 sp) 16) 0),
    forall (RSTK : rng RNG lo (Z.sub (@bv_unsigned 64 sp) lo)),
    forall (ROK : aresv_ok L RESV),
    forall (N : and (Z.le 1 n) (Z.le n AREQMAX)),
    forall (trc : list Z),
    forall (ARM : or (and (Z.lt (Z.add (@bv_unsigned 64 sp) 16) (al_top L)) (and (uchain m (al_top L) AMALLOC_PC (@bv_unsigned 64 sp) (@bv_unsigned 64 s0) 28 tr) (and (le (@length Z tr) 28) (and (@eq (list Z) trc (@cons Z (@bv_unsigned 64 ra) tr)) (rng RNG lo (Z.sub (al_top L) lo)))))) (and (Z.le (al_top L) (Z.add (@bv_unsigned 64 sp) 16)) (and (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 47)) (@eq (list Z) trc (@nil Z))))),
    forall (TRU : @In (list Z) (@cons Z AMALLOC_PC trc) (al_U L)),
    forall (LTRC : le (@length Z trc) 29),
    forall (SP47 : Z.lt (@bv_unsigned 64 sp) (Z.pow 2 47)),
    forall (NB : Z.lt 64512 n),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (RSE : @eq Z (rounded_size n) (Z.mul (Z.div (Z.add n 7) 8) 8)),
    forall (RSR : and (Z.le n (rounded_size n)) (Z.le (rounded_size n) (Z.add n 7))),
    forall (RSM : @eq Z (Z.modulo (rounded_size n) 8) 0),
    forall (NSE : @eq Z (needed_size n) (Z.add (rounded_size n) 4096)),
    let ms : Z := sec_map_size n in
    forall (MSE : @eq Z ms (Z.add (Z.mul (Z.div (Z.add (needed_size n) 4095) 4096) 4096) 4096)),
    forall (MSR : and (Z.le (Z.add (needed_size n) 4096) ms) (Z.le ms (Z.add (needed_size n) 8191))),
    forall (MSM : @eq Z (Z.modulo ms 4096) 0),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (sj : list (bv 64)),
    forall (STATS : u64arr asegs m (Z.add (al_t L) 2800) sj),
    forall (LSJ : @eq nat (@length (bv 64) sj) ASTATS_WORDS),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : ah_quar (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (HS : ah_sec (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (HD : ah_depot (@AH rc DI AQ (@ASEC_of rc) AFK) L m),
    forall (HRO : arelro m),
    forall (RT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (SBE : @eq Z (a_space_beg st) (al_space_beg L)),
    forall (PAE : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (SAL : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SLO : Z.le Shadow.KHIGH (al_space_beg L)),
    forall (SHI : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (PERC : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), let r := get_cls st c in let xc := x_cls X c in let S := size_of_class c in and (and (Z.le 0 (c_allocated_user r)) (Z.le (c_allocated_user r) (c_mapped_user r))) (and (and (Z.le (c_mapped_user r) K_FREEARR_OFF) (Z.le (Z.add (c_mapped_user r) 64) UWIN)) (and (@eq Z (Z.modulo (c_allocated_user r) S) 0) (and (@eq Z (Z.modulo (c_mapped_user r) K_USER_MAP) 0) (and (Z.le 0 (c_num_freed r)) (and (and (Z.le (Z.mul 4 (c_num_freed r)) (c_mapped_free_array r)) (Z.le (c_mapped_free_array r) K_FREEARR_MAX)) (and (@eq Z (Z.modulo (c_mapped_free_array r) K_FREEARR_MAP) 0) (and (@eq Z (Z.of_nat (@length Z (xc_free xc))) (c_num_freed r)) (and (@eq Z (Z.of_nat (@length Z (xc_cache xc))) (c_count r)) (and (and (Z.le 0 (c_count r)) (Z.le (c_count r) (max_count st c))) (and (@List.NoDup Z (@app Z (xc_free xc) (@app Z (xc_cache xc) (busy_slots X c)))) (forall (k : Z) (_ : @In Z k (@app Z (xc_free xc) (@app Z (xc_cache xc) (busy_slots X c)))), and (Z.le 0 k) (Z.lt k (ndist st c)))))))))))))),
    forall (OUTC : forall (c : Z) (_ : not (and (Z.le 1 c) (Z.lt c K_NUM_CLASSES))), @eq aclass (get_cls st c) aclass0),
    forall (BUSY : forall (b : xbusy) (_ : @In xbusy b (x_busy X)), and (and (Z.le 1 (xb_class b)) (Z.lt (xb_class b) K_NUM_CLASSES)) match xb_st b with | BLive p => and (and (Z.le 1 (xb_n b)) (Z.le (xb_n b) AREQMAX)) (and (Z.le (Z.add (rounded_size (xb_n b)) (rz_size (xb_n b))) (size_of_class (xb_class b))) (and (and (Z.le 0 (xb_b1 b)) (Z.lt (xb_b1 b) 256)) (and (@eq Z (Z.land (xb_b1 b) 3) 1) (and (and (Z.le 0 (xb_ctx b)) (Z.lt (xb_ctx b) (Z.pow 2 31))) (@eq (option achunk) (@lookup aptr achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CPrim (xb_class b) (xb_n b)))))))) | BQuar => and (and (Z.le 1 (xb_n b)) (Z.le (xb_n b) AREQMAX)) (and (Z.le (Z.add (rounded_size (xb_n b)) (rz_size (xb_n b))) (size_of_class (xb_class b))) (and (and (Z.le 0 (xb_b1 b)) (Z.lt (xb_b1 b) 256)) (and (@eq Z (Z.land (xb_b1 b) 3) 1) (and (Z.le 0 (xb_ctx b)) (Z.lt (xb_ctx b) (Z.pow 2 31)))))) | BBatch => @eq Z (xb_class b) K_BATCH_CLASS end),
    forall (LIVE : forall (p : aptr) (c n : Z) (_ : @eq (option achunk) (@lookup aptr achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CPrim c n))), @ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) (BLive p)) (and (@eq Z (xb_class b) c) (@eq Z (xb_n b) n))))),
    forall (FRESH : forall (p : BinNums.N) (ch : achunk) (_ : @eq (option achunk) (@lookup BinNums.N achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)), N.lt p (a_next st)),
    forall (UNIQ : forall (b1 b2 : xbusy) (_ : @In xbusy b1 (x_busy X)) (_ : @In xbusy b2 (x_busy X)) (_ : @eq bstate (xb_st b1) (xb_st b2)) (_ : @ex aptr (fun p : aptr => @eq bstate (xb_st b1) (BLive p))), @eq xbusy b1 b2),
    forall (CINIT : forall _ : not (@eq (list xbusy) (x_busy X) (@nil xbusy)), @eq bool (a_cinit st) true),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (OP : and (@eq Z (Z.modulo (al_ptr_array L) 4096) 0) (and (Z.le 4096 (al_ptr_array L)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)) (and (sclr (al_ptr_array L) 8388608) (iclr (al_ptr_array L) 8388608))))),
    forall (D_t_p : boxed (or (Z.le (Z.add (al_t L) 4096) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_t L)))),
    forall (D_c_p : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_ctx L)))),
    forall (kT : Z),
    forall (TBND : and (Z.le 0 kT) (Z.le kT 1)),
    forall (TBNDa : Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))),
    forall (TBNDb : Z.le (Z.mul 17594333495296 kT) (al_t L)),
    forall (jT : Z),
    forall (TIMG : and (Z.le 0 jT) (Z.le jT 1)),
    forall (TIMGa : Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))),
    forall (TIMGb : Z.le (Z.mul AddrAS.img_hi jT) (al_t L)),
    forall (CTXi : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (Z.le 0 kC) (Z.le kC 1)),
    forall (CBNDa : Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))),
    forall (CBNDb : Z.le (Z.mul 17594333495296 kC) (al_ctx L)),
    forall (NODi : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (Z.le 0 kN) (Z.le kN 1)),
    forall (NBNDa : Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))),
    forall (NBNDb : Z.le (Z.mul 17594333495296 kN) (al_nodes L)),
    forall (STOi : Z.le AddrAS.img_hi (al_store L)),
    forall (kR : Z),
    forall (SBND : and (Z.le 0 kR) (Z.le kR 1)),
    forall (SBNDa : Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kR 18446744073709551616))),
    forall (SBNDb : Z.le (Z.mul 17594333495296 kR) (al_store L)),
    forall (OPi : Z.le AddrAS.img_hi (al_ptr_array L)),
    forall (kP : Z),
    forall (OPs : and (Z.le 0 kP) (Z.le kP 1)),
    forall (OPsa : Z.le (Z.add (al_ptr_array L) 8388608) (Z.add 2147446784 (Z.mul kP 18446744073709551616))),
    forall (OPsb : Z.le (Z.mul 17594333495296 kP) (al_ptr_array L)),
    forall (OFKi : Z.le AddrAS.img_hi (al_fake L)),
    forall (kF : Z),
    forall (OFKs : and (Z.le 0 kF) (Z.le kF 1)),
    forall (OFKsa : Z.le (Z.add (al_fake L) 11571200) (Z.add 2147446784 (Z.mul kF 18446744073709551616))),
    forall (OFKsb : Z.le (Z.mul 17594333495296 kF) (al_fake L)),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (GPG : rw_cells asegs m GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (GOT : rw_cells asegs m GOT_CFLAGS (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer21common_flags_dont_useE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d___asan_shadow_memory_dynamic_address)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemBegE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemEndE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan11kHighMemEndE)) (@nil cell)))))))),
    forall (GOT80 : rw_cells asegs m (Z.add AddrAS.sec_got_lo 128) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN14__interception11real_memsetE)) (@nil cell))),
    forall (RIC : rw_cells asegs m AddrAS.a___asan_memcpy_1 (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan21replace_intrin_cachedE)) (@nil cell))),
    forall (LS1 : rw_cells asegs m AddrAS.a__ZN6__lsan18EnableInThisThreadEv_1 (@cons cell (C8 (Z_to_bv 64 16)) (@nil cell))),
    forall (REAL : rw_cells asegs m AddrAS.d__ZN14__interception11real_memcpyE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memcpy)) (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memset)) (@nil cell)))),
    forall (IMAX4 : rw_cells asegs m (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))))),
    forall (FLG5 : rw_cells asegs m AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE (@cons cell (C4 (Z_to_bv 64 4294967295)) (@cons cell (C4 (Z_to_bv 64 256)) (@cons cell (C4 (Z_to_bv 64 1024)) (@cons cell (C4 (Z_to_bv 64 16)) (@cons cell (C4 (Z_to_bv 64 2048)) (@nil cell))))))),
    forall (FLG : rw_cells asegs m (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 44) (@cons cell (C4 (Z_to_bv 64 4096)) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 190)) (@nil cell))))),
    forall (HPP : rw_cells asegs m (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 85) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (SHB : rw_cells asegs m AddrAS.d___asan_shadow_memory_dynamic_address (@cons cell (C8 (Z_to_bv 64 Shadow.KLOW)) (@nil cell))),
    forall (CANP : rw_cells asegs m AddrAS.d__ZN6__asanL17can_poison_memoryE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TI : rw_cells asegs m AddrAS.d__ZN6__asanL14tsd_key_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TK : rw_cells asegs m AddrAS.d__ZN6__asanL7tsd_keyE (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (INI2 : rw_cells asegs m AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))),
    forall (LAY : rw_cells asegs m AddrAS.d__ZN6__asan11kHighMemEndE (@cons cell (C8 (Z_to_bv 64 (Z.sub Shadow.KEND 1))) (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))))),
    forall (MCS : rw_cells asegs m AddrAS.d__ZN6__asanL19malloc_context_sizeE (@cons cell (C4 (Z_to_bv 64 30)) (@nil cell))),
    forall (OOM3 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (PGC : rw_cells asegs m AddrAS.d__ZN11__sanitizer14PageSizeCachedE (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (HK2 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell)))),
    forall (CF8 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 32) (@cons cell (C8 (Z_to_bv 64 128849084416)) (@nil cell))),
    forall (CF34 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 34) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (CSMT : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 120) (@cons cell (C8 (Z_to_bv 64 18446744073709551615)) (@nil cell))),
    forall (T88 : rw_cells asegs m ATP88 (@cons cell (C8 (Z_to_bv 64 ATSD)) (@nil cell))),
    forall (TSD : rw_cells asegs m ATSD (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (LS2 : rw_cells asegs m (Z.add ATP 16) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT8 : rw_cells asegs m (Z.add (al_ctx L) 8) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT : rw_cells asegs m (Z.add (al_ctx L) 152) (@cons cell (C8 (Z_to_bv 64 (al_t L))) (@nil cell))),
    forall (INI1 : rw_cells asegs m AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (RSS : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE 2) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (IMAX3 : rw_cells asegs m (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@nil cell))))),
    forall (TTctx : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (TT : rw_cells asegs m (Z.add (al_t L) 8) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell)))),
    forall (ARNG0 : arng L RNG st),
    forall (RCTX4 : rng RNG (al_ctx L) 4096),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i : bv 64),
    forall (fr0 junk2 : list (bv 8)),
    forall (tb : list (bv 64)),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (HspA : @eq Z (@bv_unsigned 64 spA) (Z.sub (@bv_unsigned 64 sp) 2144)),
    forall (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (@bv_unsigned 64 sp) 2320) (@bv_unsigned 64 sp)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 3168) (Z.add (al_t L) 3169)) (@nil (prod Z Z)))) m m4),
    forall (WM4 : wmono asegs m m4),
    forall (MI4 : mem_inv asegs m4),
    forall (ST4 : stk asegs m4 lo (Z.sub (@bv_unsigned 64 sp) 2272)),
    forall (m' : forall _ : bv 64, option (bv 8)),
    forall (FRa : rw_cells asegs m' (Z.sub (@bv_unsigned 64 sp) 2272) (@cons cell (CB 8 fr0) (@cons cell (C8 (Z_to_bv 64 1)) (@cons cell (C8 (Z_to_bv 64 16)) (@cons cell (C8 s11) (@cons cell (C8 s10) (@cons cell (C8 s9) (@cons cell (C8 s8) (@cons cell (C8 s7) (@cons cell (C8 s6) (@cons cell (C8 s5A) (@cons cell (C8 s4A) (@cons cell (C8 s3A) (@cons cell (C8 s2A) (@cons cell (C8 s1A) (@cons cell (C8 s0A) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE 44))) (@nil cell)))))))))))))))))),
    forall (FR16 : rw_cells asegs m' (Z.add (@bv_unsigned 64 sp) (-2144)) (@cons cell (C8 s0i) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f___interceptor_malloc 308))) (@nil cell)))),
    forall (SS : rw_cells asegs m' (Z.add (@bv_unsigned 64 sp) (-2128)) (@cons cell (C8 (Z_to_bv 64 (Z.add (Z.add (@bv_unsigned 64 sp) (-2128)) 16))) (@cons cell (C8 (Z_to_bv 64 (Z.add 1 (Z.of_nat (@length Z trc))))) (@nil cell)))),
    forall (TB : u64arr asegs m' (Z.add (Z.add (@bv_unsigned 64 sp) (-2128)) 16) tb),
    forall (LTB : @eq nat (@length (bv 64) tb) 255%nat),
    forall (TRF : @eq (list Z) (@map (bv 64) Z (@bv_unsigned 64) (@firstn (bv 64) (S (@length Z trc)) tb)) (@cons Z AMALLOC_PC trc)),
    forall (FRS : rw_cells asegs m' (Z.add (@bv_unsigned 64 sp) (-72)) (@cons cell (C8 sp) (@cons cell (CB 8 junk2) (@cons cell (C8 s5) (@cons cell (C8 s4) (@cons cell (C8 s3) (@cons cell (C8 s2) (@cons cell (C8 s1) (@cons cell (C8 s0) (@cons cell (C8 ra) (@nil cell))))))))))),
    forall (UW4 : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (AR4 : @AREP rc (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m4),
    forall (RT' : arep_rt L m4),
    forall (I32' : rw_cells asegs m4 (Z.add AINSTANCE 32) (@cons cell (C8 (Z_to_bv 64 (al_space_beg L))) (@nil cell))),
    forall (I48' : rw_cells asegs m4 (Z.add AINSTANCE 48) (@cons cell (C8 (Z_to_bv 64 (Z.add (al_space_beg L) K_SPACE_SIZE))) (@nil cell))),
    forall (I64' : rw_cells asegs m4 (Z.add AINSTANCE 64) (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (I72' : rw_cells asegs m4 (Z.add AINSTANCE 72) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))),
    forall (I112' : rw_cells asegs m4 (Z.add AINSTANCE 112) (@cons cell (C8 (Z_to_bv 64 (a_nres st))) (@cons cell (C8 (Z_to_bv 64 (a_nsec st))) (@nil cell)))),
    forall (I680' : rw_cells asegs m4 (Z.add AINSTANCE 680) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (I984' : rw_cells asegs m4 (Z.add AINSTANCE 984) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (I40' : rw_cells asegs m4 (Z.add AINSTANCE 40) (@cons cell (C4 (Z_to_bv 64 4294967295)) (@nil cell))),
    forall (I56' : rw_cells asegs m4 (Z.add AINSTANCE 56) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (T0' : rw_cells asegs m4 (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (sj4 : list (bv 64)),
    forall (STATS' : u64arr asegs m4 (Z.add (al_t L) 2800) sj4),
    forall (LSJ' : @eq nat (@length (bv 64) sj4) ASTATS_WORDS),
    forall (HS' : ah_sec (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m4),
    forall (HD' : ah_depot (@AH rc DI AQ (@ASEC_of rc) AFK) L m4),
    forall (HRO' : arelro m4),
    forall (Q1' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 260) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (Q2' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 144) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (Q3' : rw_cells asegs m4 AddrAS.d__ZN14__interception11real_memchrE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memchr)) (@nil cell))),
    forall (RT3' : arep_rt3 m4),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (order : list achunk),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (U64 : u64arr asegs m4 (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m4 (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (i : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order i) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m4 ch (Z.of_nat i) lv))),
    forall (J80 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 80) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))),
    forall (srt : bv 8),
    forall (J128 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 128) (@cons cell (C1 srt) (@nil cell))),
    forall (jstats : list (bv 8)),
    forall (J136 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 136) (@cons cell (CB (Z.to_nat 32) jstats) (@nil cell))),
    forall (jbsl : list (bv 8)),
    forall (J168 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 168) (@cons cell (CB (Z.to_nat 512) jbsl) (@nil cell))),
    forall (J681 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 681) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (jglob : list (bv 8)),
    forall (J704 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 704) (@cons cell (CB (Z.to_nat 16) jglob) (@nil cell))),
    forall (PZ : aprim0 L m4),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m4),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (GPG' : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (GOT' : rw_cells asegs m4 GOT_CFLAGS (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer21common_flags_dont_useE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d___asan_shadow_memory_dynamic_address)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemBegE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemEndE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan11kHighMemEndE)) (@nil cell)))))))),
    forall (GOT80' : rw_cells asegs m4 (Z.add AddrAS.sec_got_lo 128) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN14__interception11real_memsetE)) (@nil cell))),
    forall (RIC' : rw_cells asegs m4 AddrAS.a___asan_memcpy_1 (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan21replace_intrin_cachedE)) (@nil cell))),
    forall (LS1' : rw_cells asegs m4 AddrAS.a__ZN6__lsan18EnableInThisThreadEv_1 (@cons cell (C8 (Z_to_bv 64 16)) (@nil cell))),
    forall (REAL' : rw_cells asegs m4 AddrAS.d__ZN14__interception11real_memcpyE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memcpy)) (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memset)) (@nil cell)))),
    forall (IMAX4' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))))),
    forall (FLG5' : rw_cells asegs m4 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE (@cons cell (C4 (Z_to_bv 64 4294967295)) (@cons cell (C4 (Z_to_bv 64 256)) (@cons cell (C4 (Z_to_bv 64 1024)) (@cons cell (C4 (Z_to_bv 64 16)) (@cons cell (C4 (Z_to_bv 64 2048)) (@nil cell))))))),
    forall (FLG' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 44) (@cons cell (C4 (Z_to_bv 64 4096)) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 190)) (@nil cell))))),
    forall (HPP' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 85) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (SHB' : rw_cells asegs m4 AddrAS.d___asan_shadow_memory_dynamic_address (@cons cell (C8 (Z_to_bv 64 Shadow.KLOW)) (@nil cell))),
    forall (CANP' : rw_cells asegs m4 AddrAS.d__ZN6__asanL17can_poison_memoryE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TI' : rw_cells asegs m4 AddrAS.d__ZN6__asanL14tsd_key_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TK' : rw_cells asegs m4 AddrAS.d__ZN6__asanL7tsd_keyE (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (INI2' : rw_cells asegs m4 AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))),
    forall (LAY' : rw_cells asegs m4 AddrAS.d__ZN6__asan11kHighMemEndE (@cons cell (C8 (Z_to_bv 64 (Z.sub Shadow.KEND 1))) (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))))),
    forall (MCS' : rw_cells asegs m4 AddrAS.d__ZN6__asanL19malloc_context_sizeE (@cons cell (C4 (Z_to_bv 64 30)) (@nil cell))),
    forall (OOM3' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (PGC' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizer14PageSizeCachedE (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (HK2' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell)))),
    forall (CF8' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 32) (@cons cell (C8 (Z_to_bv 64 128849084416)) (@nil cell))),
    forall (CF34' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 34) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (CSMT' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 120) (@cons cell (C8 (Z_to_bv 64 18446744073709551615)) (@nil cell))),
    forall (T88' : rw_cells asegs m4 ATP88 (@cons cell (C8 (Z_to_bv 64 ATSD)) (@nil cell))),
    forall (TSD' : rw_cells asegs m4 ATSD (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (LS2' : rw_cells asegs m4 (Z.add ATP 16) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT8' : rw_cells asegs m4 (Z.add (al_ctx L) 8) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT' : rw_cells asegs m4 (Z.add (al_ctx L) 152) (@cons cell (C8 (Z_to_bv 64 (al_t L))) (@nil cell))),
    forall (TTctx' : rw_cells asegs m4 (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (TT' : rw_cells asegs m4 (Z.add (al_t L) 8) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell)))),
    forall (MTX : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 680) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (jslot : list (bv 8)),
    forall (JSL : forall _ : Z.lt (a_nsec st) (a_nres st), rw_cells asegs m4 (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (@cons cell (CB 8 jslot) (@nil cell))),
    forall (R11' : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE)) (@nil cell)))),
    forall (R12' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.a_fmt_fp_3 38632))) (@nil cell))),
    forall (R11h : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (NAMEP : rw_cells asegs m4 (Z.add GOT_PGSZ 8) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE)) (@nil cell))),
    forall (I64x : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 64) (@cons cell (C8 (Z_to_bv 64 4096)) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))))),
    forall (LC4 : large_cells (al_ctx L) (al_t L) (al_ptr_array L) m4),
    forall (FROK : forall (a : Z) (_ : @eq bool (@sfresh rc RESV st n a) true), and (@ablk rc a (Z.add a ms)) (and (Z.le (Z.add a ms) (@ATOP rc)) (and (or (Z.le (Z.add a ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) a)) (and (or (Z.le (Z.add a ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 4096) a)) (and (or (Z.le (Z.add a ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) a)) (fill_at m4 (shad a) (Z.div ms 8) 0)))))),
    forall (a nres' : Z),
    forall (m1 : forall _ : bv 64, option (bv 8)),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : bv 64),
    forall (HF : @eq bool (@sfresh rc RESV st n a) true),
    forall (MU1 : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (@bv_unsigned 64 sp) 2320) (Z.sub (@bv_unsigned 64 sp) 2272)) (@nil (prod Z Z))) m4 m1),
    forall (WM1 : wmono asegs m4 m1),
    forall (FPLE : fp_le RNG RNG'),
    forall (BW : fp_bw RNG'),
    forall (MUL : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (Z.sub (@bv_unsigned 64 sp) 2320) 496) (Z.sub (@bv_unsigned 64 sp) 2320)) (@cons (prod Z Z) (@pair Z Z a (Z.add a ms)) (@cons (prod Z Z) (@pair Z Z (shad a) (Z.add (shad a) (Z.div ms 8))) (@cons (prod Z Z) (@pair Z Z (Z.add AddrAS.d__ZN6__asanL8instanceE 112) (Z.add AddrAS.d__ZN6__asanL8instanceE 720)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 2800) (Z.add (al_t L) 3168)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.add (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) 8)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_ptr_array L) (Z.mul 8 (a_nres st))) (Z.add (al_ptr_array L) (Z.mul 8 nres'))) (@nil (prod Z Z))))))))) m1 m'),
    forall (WML : wmono asegs m1 m'),
    forall (MIL : mem_inv asegs m'),
    forall (STL : stk asegs m' lo (Z.sub (@bv_unsigned 64 sp) 2320)),
    forall (HDRP : rw_cells asegs m' a (@cons cell (C8 (Z_to_bv 64 a)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (a_nsec st))) (@cons cell (CB (Z.to_nat (Z.sub 4096 32)) (@repeat (bv 8) (Z_to_bv 8 0) (Z.to_nat (Z.sub 4096 32)))) (@nil cell))))))),
    forall (ZB : rw_cells asegs m' (Z.add a 4096) (@cons cell (CB (Z.to_nat (Z.sub ms 4096)) (@repeat (bv 8) (Z_to_bv 8 0) (Z.to_nat (Z.sub ms 4096)))) (@nil cell))),
    forall (SHF1 : fill_at m' (shad a) 512 250),
    forall (SHZ0 : fill_at m' (Z.add (shad a) 512) (Z.div (needed_size n) 8) 0),
    forall (SHF2 : fill_at m' (Z.add (Z.add (shad a) 512) (Z.div (needed_size n) 8)) (Z.sub (Z.sub (Z.div ms 8) 512) (Z.div (needed_size n) 8)) 250),
    forall (RCH : rng RNG' a ms),
    forall (RSCH : rng RNG' (shad a) (Z.div ms 8)),
    forall (INS : rw_cells asegs m' (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x70)) (@cons cell (C8 (Z_to_bv 64 nres')) (@cons cell (C8 (Z_to_bv 64 (Z.add (a_nsec st) 1))) (@nil cell)))),
    forall (SRT : rw_cells asegs m' (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x80)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (JST : junk_at m' (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x88)) 32),
    forall (JBS : junk_at m' (addr! (AddrAS.d__ZN6__asanL8instanceE + 0xa8)) 512),
    forall (MTX9 : rw_cells asegs m' (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x2a8)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (JGL : junk_at m' (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x2c0)) 16),
    forall (sj9 : list (bv 64)),
    forall (STATS9 : u64arr asegs m' (Z.add (al_t L) 2800) sj9),
    forall (LSJ9 : @eq nat (@length (bv 64) sj9) 46%nat),
    forall (PAS : rw_cells asegs m' (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (@cons cell (C8 (Z_to_bv 64 a)) (@nil cell))),
    forall (NRB' : Z.le nres' 1048576),
    forall (PCL : poison_cells m'),
    forall (TIL : rw_cells asegs m' AddrAS.d__ZN6__asanL14tsd_key_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TKL : rw_cells asegs m' AddrAS.d__ZN6__asanL7tsd_keyE (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (T88L : rw_cells asegs m' ATP88 (@cons cell (C8 (Z_to_bv 64 ATSD)) (@nil cell))),
    forall (TSDL : rw_cells asegs m' ATSD (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (CTL : rw_cells asegs m' (Z.add (al_ctx L) 152) (@cons cell (C8 (Z_to_bv 64 (al_t L))) (@nil cell))),
    forall (I64L : rw_cells asegs m' (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x40)) (@cons cell (C8 (Z_to_bv 64 4096)) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))))),
    forall (STc : stk asegs m' lo (Z.sub (@bv_unsigned 64 sp) 2272)),
    forall (AAL : @eq Z (Z.modulo a 4096) 0),
    forall (AHI0 : @ablk rc a (Z.add a (sec_map_size n))),
    forall (ACE : Z.le (Z.add a ms) (@ATOP rc)),
    forall (MSP : Z.lt 0 ms),
    forall (kA : Z),
    forall (ABND : and (Z.le 0 kA) (Z.le kA 1)),
    forall (ABNDa : Z.le AddrAS.img_hi a),
    forall (ABNDb : Z.le (Z.mul 17594333495296 kA) a),
    forall (ABNDc : Z.le (Z.add a (sec_map_size n)) (Z.add 2147446784 (Z.mul kA 18446744073709551616))),
    forall (ABNDd : Z.le (Z.add a (sec_map_size n)) (@ATOP rc)),
    forall (kS : Z),
    forall (ASD : and (Z.le 0 kS) (Z.le kS 1)),
    forall (ASDa : Z.le (Z.add a (sec_map_size n)) (Z.add (shad a) (Z.mul kS 18446744073709551616))),
    forall (ASDb : Z.le (Z.add (Z.add (shad a) (Z.div (sec_map_size n) 8)) 8) (Z.add a (Z.mul (Z.sub 1 kS) 18446744073709551616))),
    forall (SA1 : Z.le 2148429312 (shad a)),
    forall (SA3 : Z.le (Z.add (shad a) (Z.div (sec_map_size n) 8)) 17594333495296),
    forall (VC : sec_clear L a ms),
    forall (C_t : or (Z.le (Z.add a ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) a)),
    forall (C_c : or (Z.le (Z.add a ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) a)),
    forall (C_r : or (Z.le (Z.add a ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) a)),
    forall (C_p : or (Z.le (Z.add a ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) a)),
    forall (C_n : or (Z.le (Z.add a ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) a)),
    forall (C_s : or (Z.le (Z.add a ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) a)),
    forall (C_f : or (Z.le (Z.add a ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) a)),
    forall (C_d : or (Z.le (Z.add a ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) a)),
    forall (NR' : or (and (not (@eq Z (a_nsec st) (a_nres st))) (@eq Z nres' (a_nres st))) (and (@eq Z (a_nsec st) (a_nres st)) (and (@eq Z nres' (Z.add (a_nres st) 16384)) (rw_cells asegs m' (Z.add (Z.add (al_ptr_array L) (Z.mul 8 (a_nres st))) 8) (@cons cell (CB (Z.to_nat (Z.sub 131072 8)) (@repeat (bv 8) (Z_to_bv 8 0) (Z.to_nat (Z.sub 131072 8)))) (@nil cell)))))),
    forall (RPA' : rng RNG' (al_ptr_array L) (Z.mul 8 nres')),
    forall (WTF : @wt_facts rc L (@bv_unsigned 64 sp) lo a ms (a_nsec st) (a_nres st) nres'),
    forall (MUS : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (@bv_unsigned 64 sp) 2816) (Z.sub (@bv_unsigned 64 sp) 2272)) (@cons (prod Z Z) (@pair Z Z a (Z.add a ms)) (@cons (prod Z Z) (@pair Z Z (shad a) (Z.add (shad a) (Z.div ms 8))) (@cons (prod Z Z) (@pair Z Z (Z.add AddrAS.d__ZN6__asanL8instanceE 112) (Z.add AddrAS.d__ZN6__asanL8instanceE 720)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 2800) (Z.add (al_t L) 3168)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.add (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) 8)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_ptr_array L) (Z.mul 8 (a_nres st))) (Z.add (al_ptr_array L) (Z.mul 8 nres'))) (@nil (prod Z Z))))))))) m4 m'),
    forall (WMS : wmono asegs m4 m'),
    forall (MUT : munch (@List.filter (prod Z Z) nonempty (WT L (@bv_unsigned 64 sp) a ms (a_nsec st) (a_nres st) nres')) m4 m'),
    forall (RTL : arep_rt L m'),
    forall (RT2L : arep_rt2 m'),
    forall (RT3L : arep_rt3 m'),
    forall (HROL : arelro m'),
    forall (PMC : premap_cells m'),
    forall (LS1L : rw_cells asegs m' AddrAS.a__ZN6__lsan18EnableInThisThreadEv_1 (@cons cell (C8 (Z_to_bv 64 16)) (@nil cell))),
    forall (FLGL : rw_cells asegs m' (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 44) (@cons cell (C4 (Z_to_bv 64 4096)) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 190)) (@nil cell))))),
    forall (HPPL : rw_cells asegs m' (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 85) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (HK2L : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell)))),
    forall (LS2L : rw_cells asegs m' (Z.add ATP 16) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT8L : rw_cells asegs m' (Z.add (al_ctx L) 8) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (HK1L : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (I64a : rw_cells asegs m' (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x40)) (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (I32L : rw_cells asegs m' (Z.add AddrAS.d__ZN6__asanL8instanceE 32) (@cons cell (C8 (Z_to_bv 64 (al_space_beg L))) (@nil cell))),
    forall (TTL : rw_cells asegs m' (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (DEPL : @ADEPOT rc DI L m'),
    forall (ORS : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (sclr (al_res L) 137439023104) (iclr (al_res L) 137439023104))))),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (DJSB : or (Z.le (Z.add a ms) (al_space_beg L)) (Z.le (Z.add (al_space_beg L) 137438953472) a)),
    forall (RSTK' : rng RNG' lo (Z.sub (@bv_unsigned 64 sp) lo)),
    forall (RCTX' : rng RNG' (al_ctx L) 4096),
    forall (RT4' : rng RNG' (al_t L) 4096),
    forall (RNO' : rng RNG' (al_nodes L) 1048576),
    forall (RSTO' : rng RNG' (al_store L) 8388608),
    forall (RNG'0 : footprint) (m'0 : forall _ : bv 64, option (bv 8)) (id : Z) (sj' : list (bv 64)) (t0'0 t1'0 t2'0 a1'0 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : bv 64) (_ : @malloc_postS rc DI L RNG' sp n (al_t L) a ms (a_nsec st) lo m' RNG'0 m'0 id sj'), @implF node asegs (at_nodeA asegs) fstepS (exc (prod astate (option BinNums.N))) RNG'0 (@aembed (@ATOP rc) (prod astate (option BinNums.N)) (@aret (prod astate (option BinNums.N)) (@pair astate (option BinNums.N) (st_sec st nres' a ms n) (@Some BinNums.N (a_next st))))) (@epostF (prod astate (option BinNums.N)) (fun r RNG' ms' => @amalloc_post rc CI (@AHEAP_P rc (@AH rc DI AQ (@ASEC_of rc) AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m r RNG' ms' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem ms'))) (MS (mkR ra sp gp tp t0'0 t1'0 t2'0 s0 s1 (Z_to_bv 64 (Z.add a 6144)) a1'0 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'0 t4'0 t5'0 t6'0) F (ret_pc ra) fc (@None (bv 64)) m'0 (seg_rom asegs)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st LB n lo tr RESV PRIM ALO RNG' RIMG RT4 RCTX RNO RSTO RRI RFK RSFK RDTLS RCLS RPA RSECS RPSH X AR BL HFK MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK N trc ARM TRU LTRC SP47 NB RZ RSE RSR RSM NSE ms MSE MSR MSM WF RT INST T0 T40 CACHES CSTATS sj STATS LSJ UNW TFS TSH CLS HQ HS HD HRO RT2 AVL RT3 SBE PAE SAL SLO SHI PERC OUTC BUSY LIVE FRESH UNIQ CINIT SP1 SP2 SP3 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 OP D_t_p D_c_p kT TBND TBNDa TBNDb jT TIMG TIMGa TIMGb CTXi kC CBND CBNDa CBNDb NODi kN NBND NBNDa NBNDb STOi kR SBND SBNDa SBNDb OPi kP OPs OPsa OPsb OFKi kF OFKs OFKsa OFKsb RHI GPG GOT GOT80 RIC LS1 REAL IMAX4 FLG5 FLG HPP SHB CANP TI TK INI2 LAY MCS OOM3 PGC HK2 CF8 CF34 CSMT T88 TSD LS2 CT8 CT INI1 RSS IMAX3 TTctx TT ARNG0 RCTX4 SPR spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i fr0 junk2 tb m4 HspA MU4 WM4 MI4 ST4 m' FRa FR16 SS TB LTB TRF FRS UW4 AR4 RT' I32' I48' I64' I72' I112' I680' I984' I40' I56' T0' sj4 STATS' LSJ' HS' HD' HRO' Q1' Q2' Q3' RT3' WFS order PO U64 JK PER J80 srt J128 jstats J136 jbsl J168 J681 jglob J704 PZ SHZ WP WR WL WB WF1 WD GPG' GOT' GOT80' RIC' LS1' REAL' IMAX4' FLG5' FLG' HPP' SHB' CANP' TI' TK' INI2' LAY' MCS' OOM3' PGC' HK2' CF8' CF34' CSMT' T88' TSD' LS2' CT8' CT' TTctx' TT' MTX jslot JSL R11' R12' R11h NAMEP I64x LC4 FROK a nres' m1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HF MU1 WM1 FPLE BW MUL WML MIL STL HDRP ZB SHF1 SHZ0 SHF2 RCH RSCH INS SRT JST JBS MTX9 JGL sj9 STATS9 LSJ9 PAS NRB' PCL TIL TKL T88L TSDL CTL I64L STc AAL AHI0 ACE MSP kA ABND ABNDa ABNDb ABNDc ABNDd kS ASD ASDa ASDb SA1 SA3 VC C_t C_c C_r C_p C_n C_s C_f C_d NR' RPA' WTF MUS WMS MUT RTL RT2L RT3L HROL PMC LS1L FLGL HPPL HK2L LS2L CT8L HK1L I64a I32L TTL DEPL ORS RSP DJSB RSTK' RCTX' RT4' RNO' RSTO'.
    pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSB). fold ms in MSB.
    pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSBx). fold ms in MSBx.
    intros RNG5 m5 id sj5 t0d t1d t2d a1d a2d a3d a4d a5d a6d a7d t3d t4d t5d t6d PM.
    unfold malloc_postS in PM. cbv zeta in PM.
    destruct PM as (FPLE5 & MU5 & WM5 & MI5 & ST5 & IDR & STATS5 & LSJ5 & HDR5 & PGJ5 & MAG5 & LCJ5 & AHD5 & USR5 & TLJ5 & SHF5 & SHU5 & SHT5 & DEP5 & PC5 & PMC5).
    apply implS_ret. apply evtF_done.
    pose proof (ad_nodes_ptr L ALO) as D_n_p. pose proof (ad_store_ptr L ALO) as D_s_p. unfold adisj in D_n_p, D_s_p.
     
    xport UW4 MU5 WM5 ltac:(ub DL7; ub DL8; clear -Y Y0 SPR LO BOT STK3 AHI0 ACE TL1 TL2 SA1 SA3 DL1 DL2 DL4 DL5 C_t TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia).
    xport INS MU5 WM5 ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia).
    xport SRT MU5 WM5 ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia).
    xport MTX9 MU5 WM5 ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia).
    xport PAS MU5 WM5 ltac:(ub D_t_p; clear -Y SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL2 DL4 DL5 OP WB C_p D_n_p D_s_p WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold wt_facts, AMALLOC_STACK in *; dlia).
    assert (JSTq : junk_at m5 (AddrAS.d__ZN6__asanL8instanceE + 0x88) 32).
    { eapply junk_frame; [exact JST| exact MU5| exact WM5| intros _]. cbn [disjoint_from fst snd]. clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia. }
    assert (JBSq : junk_at m5 (AddrAS.d__ZN6__asanL8instanceE + 0xa8) 512).
    { eapply junk_frame; [exact JBS| exact MU5| exact WM5| intros _]. cbn [disjoint_from fst snd]. clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia. }
    assert (JGLq : junk_at m5 (AddrAS.d__ZN6__asanL8instanceE + 0x2c0) 16).
    { eapply junk_frame; [exact JGL| exact MU5| exact WM5| intros _]. cbn [disjoint_from fst snd]. clear -SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL4 TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold AMALLOC_STACK in *; dlia. }
    assert (NR5 : (a_nsec st <> a_nres st /\ nres' = a_nres st)
                  \/ (a_nsec st = a_nres st /\ nres' = a_nres st + 16384
                      /\ rw_cells asegs m5 (al_ptr_array L + 8 * a_nres st + 8) [CB (Z.to_nat (131072 - 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (131072 - 8)))])).
    { destruct NR' as [D|(D1 & D2 & ZC)]; [left; exact D| right]. split; [exact D1|]. split; [exact D2|].
      xport ZC MU5 WM5 ltac:(ub D_t_p; clear -Y SPR LO BOT STK3 AHI0 ACE TL1 SA1 SA3 DL1 DL2 DL4 DL5 OP WB NRB' D2 C_p D_n_p D_s_p WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb; unfold wt_facts, AMALLOC_STACK in *; dlia). exact ZC. }
     
    assert (MUW : munch (WT L (bv_unsigned sp) a ms (a_nsec st) (a_nres st) nres') m m5).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU4]|].
      2: eapply munch_trans; [eapply munch_weaken; [| exact MUS]| eapply munch_weaken; [| exact MU5]].
      all: unfold WT, sub_fp, AINSTANCE; cbn [outside]; clear -MSB; intros q Hq; lia. }
    assert (WMW : wmono asegs m m5). { eapply wmono_trans; [exact WM4|]. eapply wmono_trans; [exact WMS| exact WM5]. }
    cbv beta; split; [| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepFrameSA.imgsh_keep_of_wmono m m5 WMW)].
    assert (USR : junk_at m5 (a + 6144) (ms - 6144)).
    { replace (ms - 6144) with (Z.of_nat (cells_size [CB (Z.to_nat n) (repeat (Z_to_bv 8 190) (Z.to_nat (Z.min n 4096)) ++ repeat (Z_to_bv 8 0) (Z.to_nat n - Z.to_nat (Z.min n 4096)))]) + (ms - 6144 - n))
        by (cbn [cells_size csize]; clear -N; lia).
      apply junk_merge; [eapply junk_of_cells; exact USR5| cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by (clear -N; lia); exact TLJ5| clear; lia| clear -MSR NSE RSR N; lia]. }
    destruct (store_sec DI AQ AFK HL CI CI_OK CI_OK2 L RNG RNG5 (bv_unsigned sp) lo m m5 st X LB n a nres' id sj5 RESV
                ALO ARNG0 AR BL HFK N PRIM HF ROK) as [PRES AHP5].
    all: try lazymatch goal with
         | |- fp_le _ _ => eapply fp_le_trans; [exact FPLE| exact FPLE5]
         | |- munch _ _ _ => exact MUW
         | |- wmono _ _ _ => exact WMW
         | |- u64arr _ _ _ _ => exact STATS5
         | |- ADEPOT _ _ _ => exact DEP5
         | |- junk_at _ (_ + 6144) _ => exact USR
         | |- junk_at _ _ _ => assumption
         | |- fill_at _ _ _ _ => assumption
         | |- rng _ (shad _) _ => eapply rng_fp_le; [exact FPLE5| exact RSCH]
         | |- rng _ (al_ptr_array _) _ => eapply rng_fp_le; [exact FPLE5| exact RPA']
         | |- rng _ _ _ => eapply rng_fp_le; [exact FPLE5| exact RCH]
         | |- _ \/ _ => exact NR5
         | |- rw_cells _ _ _ _ => assumption
         | |- @eq nat _ _ => exact LSJ5
         | |- _ => clear -LO BOT STK3 SP47 IDR NRB'; unfold AMALLOC_STACK in *; lia
         end.
    all: match goal with |- amalloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => idtac | |- ?G => idtac "REMST" G end.
    unfold amalloc_post. split; [eapply fp_le_trans; [exact FPLE| exact FPLE5]|].
    do 15 eexists. exists m5. split; [reflexivity|]. split; [exact MI5|]. split; [exact ST5|]. split; [exact PRES|].
    cbn [fst snd]. eexists (a + 6144), _. split; [reflexivity|].
    split. { unfold ablock_range. atop_facts. pose proof (sec_facts n N PRIM) as (_ & _ & _ & RSRx & _ & NSEx & MSEx & _). fold ms in MSEx. clear -AHI0 ACE AAL N MSR NSE RSR RSRx NSEx MSEx ABND ABNDa ABNDb ABNDc ABNDd.
             split; [eapply ablk_sub; [exact AHI0| lia| lia]|]. split; [lia|]. split; [lia|]. Z.div_mod_to_equations. lia. }    
    split; [exact AHP5|]. split; [exact USR5|].
    split; [eapply rng_sub'; [eapply rng_fp_le; [exact FPLE5| exact RCH]|]; clear -N MSR NSE RSR; lia|].
    split. { eapply rng_sub'; [eapply rng_fp_le; [exact FPLE5| exact RSCH]|]. rewrite !shad_div, shlen_div. clear -N MSR NSE RSE RSR AAL MSM. Z.div_mod_to_equations. lia. }
    intros _. unfold aptr_addr. pose proof (st_sec_fields st nres' a ms n) as (_ & _ & _ & _ & _ & _ & E7 & _). rewrite E7, lookup_insert_eq.
    cbn [chunk_user_beg]. unfold PG. rewrite RZ. clear; lia.
  Qed.

   
  Local Lemma amalloc_sec_fresh :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (F : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (n lo : Z),
    forall (tr : list Z),
    forall (RESV : list (prod Z Z)),
    forall (PRIM : @eq bool (is_primary n) false),
    forall (ALO : @alayout_ok rc L),
    forall (RIMG : rng RNG 65536 (Z.sub AddrAS.img_hi 65536)),
    forall (RT4 : rng RNG (al_t L) 4096),
    forall (RCTX : rng RNG (al_ctx L) 65536),
    forall (RNO : rng RNG (al_nodes L) 1048576),
    forall (RSTO : rng RNG (al_store L) 8388608),
    forall (RRI : rng RNG (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA),
    forall (RFK : rng RNG (al_fake L) 11571200),
    forall (RSFK : rng RNG (shad (al_fake L)) (shlen 11571200)),
    forall (RDTLS : rng RNG (al_dtls L) 4096),
    forall (RCLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), let r := get_cls st c in and (rng RNG (aregion L c) (c_mapped_user r)) (and (rng RNG (shad (aregion L c)) (shlen (c_mapped_user r))) (and (rng RNG (afreearr L c) (c_mapped_free_array r)) (rng RNG (shad (afreearr L c)) (shlen (c_mapped_free_array r)))))),
    forall (RPA : rng RNG (al_ptr_array L) (Z.mul 8 (a_nres st))),
    forall (RSECS : RSEC (sec_chunks_of st) RNG),
    forall (RPSH : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), rng RNG (Z.sub (shad (aregion L c)) 4096) (Z.add (shlen UWIN) 4096)),
    forall (X : aconc),
    forall (AR : @AREP rc (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : ah_fake (@AH rc DI AQ (@ASEC_of rc) AFK) L LB m),
    forall (MI : mem_inv asegs m),
    forall (ST : stk asegs m lo (@bv_unsigned 64 sp)),
    forall (BOT : Z.le (Z.add (@ATOP rc) 4096) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) AMALLOC_STACK)),
    forall (TP : @eq (bv 64) tp (Z_to_bv 64 ATP)),
    forall (Ha0 : @eq (bv 64) a0 (Z_to_bv 64 n)),
    forall (NR : and (Z.le 1 n) (Z.le n AREQMAX)),
    forall (AUNW : aunw m L RNG lo AMALLOC_PC sp s0 ra tr),
    forall (S0NE : not (@eq Z (@bv_unsigned 64 s0) (Z.add (@bv_unsigned 64 sp) 8))),
    forall (RA4 : Z.le 4096 (@bv_unsigned 64 ra)),
    forall (RANE : not (@eq Z (@bv_unsigned 64 ra) AMALLOC_PC)),
    forall (SP16 : @eq Z (Z.modulo (@bv_unsigned 64 sp) 16) 0),
    forall (RSTK : rng RNG lo (Z.sub (@bv_unsigned 64 sp) lo)),
    forall (ROK : aresv_ok L RESV),
    forall (N : and (Z.le 1 n) (Z.le n AREQMAX)),
    forall (trc : list Z),
    forall (ARM : or (and (Z.lt (Z.add (@bv_unsigned 64 sp) 16) (al_top L)) (and (uchain m (al_top L) AMALLOC_PC (@bv_unsigned 64 sp) (@bv_unsigned 64 s0) 28 tr) (and (le (@length Z tr) 28) (and (@eq (list Z) trc (@cons Z (@bv_unsigned 64 ra) tr)) (rng RNG lo (Z.sub (al_top L) lo)))))) (and (Z.le (al_top L) (Z.add (@bv_unsigned 64 sp) 16)) (and (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 47)) (@eq (list Z) trc (@nil Z))))),
    forall (TRU : @In (list Z) (@cons Z AMALLOC_PC trc) (al_U L)),
    forall (LTRC : le (@length Z trc) 29),
    forall (SP47 : Z.lt (@bv_unsigned 64 sp) (Z.pow 2 47)),
    forall (NB : Z.lt 64512 n),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (RSE : @eq Z (rounded_size n) (Z.mul (Z.div (Z.add n 7) 8) 8)),
    forall (RSR : and (Z.le n (rounded_size n)) (Z.le (rounded_size n) (Z.add n 7))),
    forall (RSM : @eq Z (Z.modulo (rounded_size n) 8) 0),
    forall (NSE : @eq Z (needed_size n) (Z.add (rounded_size n) 4096)),
    let ms : Z := sec_map_size n in
    forall (MSE : @eq Z ms (Z.add (Z.mul (Z.div (Z.add (needed_size n) 4095) 4096) 4096) 4096)),
    forall (MSR : and (Z.le (Z.add (needed_size n) 4096) ms) (Z.le ms (Z.add (needed_size n) 8191))),
    forall (MSM : @eq Z (Z.modulo ms 4096) 0),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (sj : list (bv 64)),
    forall (STATS : u64arr asegs m (Z.add (al_t L) 2800) sj),
    forall (LSJ : @eq nat (@length (bv 64) sj) ASTATS_WORDS),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : ah_quar (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (HS : ah_sec (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (HD : ah_depot (@AH rc DI AQ (@ASEC_of rc) AFK) L m),
    forall (HRO : arelro m),
    forall (RT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (SBE : @eq Z (a_space_beg st) (al_space_beg L)),
    forall (PAE : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (SAL : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SLO : Z.le Shadow.KHIGH (al_space_beg L)),
    forall (SHI : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (PERC : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), let r := get_cls st c in let xc := x_cls X c in let S := size_of_class c in and (and (Z.le 0 (c_allocated_user r)) (Z.le (c_allocated_user r) (c_mapped_user r))) (and (and (Z.le (c_mapped_user r) K_FREEARR_OFF) (Z.le (Z.add (c_mapped_user r) 64) UWIN)) (and (@eq Z (Z.modulo (c_allocated_user r) S) 0) (and (@eq Z (Z.modulo (c_mapped_user r) K_USER_MAP) 0) (and (Z.le 0 (c_num_freed r)) (and (and (Z.le (Z.mul 4 (c_num_freed r)) (c_mapped_free_array r)) (Z.le (c_mapped_free_array r) K_FREEARR_MAX)) (and (@eq Z (Z.modulo (c_mapped_free_array r) K_FREEARR_MAP) 0) (and (@eq Z (Z.of_nat (@length Z (xc_free xc))) (c_num_freed r)) (and (@eq Z (Z.of_nat (@length Z (xc_cache xc))) (c_count r)) (and (and (Z.le 0 (c_count r)) (Z.le (c_count r) (max_count st c))) (and (@List.NoDup Z (@app Z (xc_free xc) (@app Z (xc_cache xc) (busy_slots X c)))) (forall (k : Z) (_ : @In Z k (@app Z (xc_free xc) (@app Z (xc_cache xc) (busy_slots X c)))), and (Z.le 0 k) (Z.lt k (ndist st c)))))))))))))),
    forall (OUTC : forall (c : Z) (_ : not (and (Z.le 1 c) (Z.lt c K_NUM_CLASSES))), @eq aclass (get_cls st c) aclass0),
    forall (BUSY : forall (b : xbusy) (_ : @In xbusy b (x_busy X)), and (and (Z.le 1 (xb_class b)) (Z.lt (xb_class b) K_NUM_CLASSES)) match xb_st b with | BLive p => and (and (Z.le 1 (xb_n b)) (Z.le (xb_n b) AREQMAX)) (and (Z.le (Z.add (rounded_size (xb_n b)) (rz_size (xb_n b))) (size_of_class (xb_class b))) (and (and (Z.le 0 (xb_b1 b)) (Z.lt (xb_b1 b) 256)) (and (@eq Z (Z.land (xb_b1 b) 3) 1) (and (and (Z.le 0 (xb_ctx b)) (Z.lt (xb_ctx b) (Z.pow 2 31))) (@eq (option achunk) (@lookup aptr achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CPrim (xb_class b) (xb_n b)))))))) | BQuar => and (and (Z.le 1 (xb_n b)) (Z.le (xb_n b) AREQMAX)) (and (Z.le (Z.add (rounded_size (xb_n b)) (rz_size (xb_n b))) (size_of_class (xb_class b))) (and (and (Z.le 0 (xb_b1 b)) (Z.lt (xb_b1 b) 256)) (and (@eq Z (Z.land (xb_b1 b) 3) 1) (and (Z.le 0 (xb_ctx b)) (Z.lt (xb_ctx b) (Z.pow 2 31)))))) | BBatch => @eq Z (xb_class b) K_BATCH_CLASS end),
    forall (LIVE : forall (p : aptr) (c n : Z) (_ : @eq (option achunk) (@lookup aptr achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CPrim c n))), @ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) (BLive p)) (and (@eq Z (xb_class b) c) (@eq Z (xb_n b) n))))),
    forall (FRESH : forall (p : BinNums.N) (ch : achunk) (_ : @eq (option achunk) (@lookup BinNums.N achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)), N.lt p (a_next st)),
    forall (UNIQ : forall (b1 b2 : xbusy) (_ : @In xbusy b1 (x_busy X)) (_ : @In xbusy b2 (x_busy X)) (_ : @eq bstate (xb_st b1) (xb_st b2)) (_ : @ex aptr (fun p : aptr => @eq bstate (xb_st b1) (BLive p))), @eq xbusy b1 b2),
    forall (CINIT : forall _ : not (@eq (list xbusy) (x_busy X) (@nil xbusy)), @eq bool (a_cinit st) true),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (OP : and (@eq Z (Z.modulo (al_ptr_array L) 4096) 0) (and (Z.le 4096 (al_ptr_array L)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)) (and (sclr (al_ptr_array L) 8388608) (iclr (al_ptr_array L) 8388608))))),
    forall (D_t_p : boxed (or (Z.le (Z.add (al_t L) 4096) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_t L)))),
    forall (D_c_p : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_ctx L)))),
    forall (kT : Z),
    forall (TBND : and (Z.le 0 kT) (Z.le kT 1)),
    forall (TBNDa : Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))),
    forall (TBNDb : Z.le (Z.mul 17594333495296 kT) (al_t L)),
    forall (jT : Z),
    forall (TIMG : and (Z.le 0 jT) (Z.le jT 1)),
    forall (TIMGa : Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))),
    forall (TIMGb : Z.le (Z.mul AddrAS.img_hi jT) (al_t L)),
    forall (CTXi : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (Z.le 0 kC) (Z.le kC 1)),
    forall (CBNDa : Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))),
    forall (CBNDb : Z.le (Z.mul 17594333495296 kC) (al_ctx L)),
    forall (NODi : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (Z.le 0 kN) (Z.le kN 1)),
    forall (NBNDa : Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))),
    forall (NBNDb : Z.le (Z.mul 17594333495296 kN) (al_nodes L)),
    forall (STOi : Z.le AddrAS.img_hi (al_store L)),
    forall (kR : Z),
    forall (SBND : and (Z.le 0 kR) (Z.le kR 1)),
    forall (SBNDa : Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kR 18446744073709551616))),
    forall (SBNDb : Z.le (Z.mul 17594333495296 kR) (al_store L)),
    forall (OPi : Z.le AddrAS.img_hi (al_ptr_array L)),
    forall (kP : Z),
    forall (OPs : and (Z.le 0 kP) (Z.le kP 1)),
    forall (OPsa : Z.le (Z.add (al_ptr_array L) 8388608) (Z.add 2147446784 (Z.mul kP 18446744073709551616))),
    forall (OPsb : Z.le (Z.mul 17594333495296 kP) (al_ptr_array L)),
    forall (OFKi : Z.le AddrAS.img_hi (al_fake L)),
    forall (kF : Z),
    forall (OFKs : and (Z.le 0 kF) (Z.le kF 1)),
    forall (OFKsa : Z.le (Z.add (al_fake L) 11571200) (Z.add 2147446784 (Z.mul kF 18446744073709551616))),
    forall (OFKsb : Z.le (Z.mul 17594333495296 kF) (al_fake L)),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (GPG : rw_cells asegs m GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (GOT : rw_cells asegs m GOT_CFLAGS (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer21common_flags_dont_useE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d___asan_shadow_memory_dynamic_address)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemBegE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemEndE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan11kHighMemEndE)) (@nil cell)))))))),
    forall (GOT80 : rw_cells asegs m (Z.add AddrAS.sec_got_lo 128) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN14__interception11real_memsetE)) (@nil cell))),
    forall (RIC : rw_cells asegs m AddrAS.a___asan_memcpy_1 (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan21replace_intrin_cachedE)) (@nil cell))),
    forall (LS1 : rw_cells asegs m AddrAS.a__ZN6__lsan18EnableInThisThreadEv_1 (@cons cell (C8 (Z_to_bv 64 16)) (@nil cell))),
    forall (REAL : rw_cells asegs m AddrAS.d__ZN14__interception11real_memcpyE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memcpy)) (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memset)) (@nil cell)))),
    forall (IMAX4 : rw_cells asegs m (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))))),
    forall (FLG5 : rw_cells asegs m AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE (@cons cell (C4 (Z_to_bv 64 4294967295)) (@cons cell (C4 (Z_to_bv 64 256)) (@cons cell (C4 (Z_to_bv 64 1024)) (@cons cell (C4 (Z_to_bv 64 16)) (@cons cell (C4 (Z_to_bv 64 2048)) (@nil cell))))))),
    forall (FLG : rw_cells asegs m (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 44) (@cons cell (C4 (Z_to_bv 64 4096)) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 190)) (@nil cell))))),
    forall (HPP : rw_cells asegs m (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 85) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (SHB : rw_cells asegs m AddrAS.d___asan_shadow_memory_dynamic_address (@cons cell (C8 (Z_to_bv 64 Shadow.KLOW)) (@nil cell))),
    forall (CANP : rw_cells asegs m AddrAS.d__ZN6__asanL17can_poison_memoryE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TI : rw_cells asegs m AddrAS.d__ZN6__asanL14tsd_key_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TK : rw_cells asegs m AddrAS.d__ZN6__asanL7tsd_keyE (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (INI2 : rw_cells asegs m AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))),
    forall (LAY : rw_cells asegs m AddrAS.d__ZN6__asan11kHighMemEndE (@cons cell (C8 (Z_to_bv 64 (Z.sub Shadow.KEND 1))) (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))))),
    forall (MCS : rw_cells asegs m AddrAS.d__ZN6__asanL19malloc_context_sizeE (@cons cell (C4 (Z_to_bv 64 30)) (@nil cell))),
    forall (OOM3 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (PGC : rw_cells asegs m AddrAS.d__ZN11__sanitizer14PageSizeCachedE (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (HK2 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell)))),
    forall (CF8 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 32) (@cons cell (C8 (Z_to_bv 64 128849084416)) (@nil cell))),
    forall (CF34 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 34) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (CSMT : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 120) (@cons cell (C8 (Z_to_bv 64 18446744073709551615)) (@nil cell))),
    forall (T88 : rw_cells asegs m ATP88 (@cons cell (C8 (Z_to_bv 64 ATSD)) (@nil cell))),
    forall (TSD : rw_cells asegs m ATSD (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (LS2 : rw_cells asegs m (Z.add ATP 16) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT8 : rw_cells asegs m (Z.add (al_ctx L) 8) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT : rw_cells asegs m (Z.add (al_ctx L) 152) (@cons cell (C8 (Z_to_bv 64 (al_t L))) (@nil cell))),
    forall (INI1 : rw_cells asegs m AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (RSS : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE 2) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (IMAX3 : rw_cells asegs m (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@nil cell))))),
    forall (TTctx : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (TT : rw_cells asegs m (Z.add (al_t L) 8) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell)))),
    forall (ARNG0 : arng L RNG st),
    forall (RCTX4 : rng RNG (al_ctx L) 4096),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i : bv 64),
    forall (fr0 junk2 : list (bv 8)),
    forall (tb : list (bv 64)),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (HspA : @eq Z (@bv_unsigned 64 spA) (Z.sub (@bv_unsigned 64 sp) 2144)),
    forall (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (@bv_unsigned 64 sp) 2320) (@bv_unsigned 64 sp)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 3168) (Z.add (al_t L) 3169)) (@nil (prod Z Z)))) m m4),
    forall (WM4 : wmono asegs m m4),
    forall (MI4 : mem_inv asegs m4),
    forall (ST4 : stk asegs m4 lo (Z.sub (@bv_unsigned 64 sp) 2272)),
    forall (FRa : rw_cells asegs m4 (Z.sub (@bv_unsigned 64 sp) 2272) (@cons cell (CB 8 fr0) (@cons cell (C8 (Z_to_bv 64 1)) (@cons cell (C8 (Z_to_bv 64 16)) (@cons cell (C8 s11) (@cons cell (C8 s10) (@cons cell (C8 s9) (@cons cell (C8 s8) (@cons cell (C8 s7) (@cons cell (C8 s6) (@cons cell (C8 s5A) (@cons cell (C8 s4A) (@cons cell (C8 s3A) (@cons cell (C8 s2A) (@cons cell (C8 s1A) (@cons cell (C8 s0A) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE 44))) (@nil cell)))))))))))))))))),
    forall (FR16 : rw_cells asegs m4 (Z.add (@bv_unsigned 64 sp) (-2144)) (@cons cell (C8 s0i) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f___interceptor_malloc 308))) (@nil cell)))),
    forall (SS : rw_cells asegs m4 (Z.add (@bv_unsigned 64 sp) (-2128)) (@cons cell (C8 (Z_to_bv 64 (Z.add (Z.add (@bv_unsigned 64 sp) (-2128)) 16))) (@cons cell (C8 (Z_to_bv 64 (Z.add 1 (Z.of_nat (@length Z trc))))) (@nil cell)))),
    forall (TB : u64arr asegs m4 (Z.add (Z.add (@bv_unsigned 64 sp) (-2128)) 16) tb),
    forall (LTB : @eq nat (@length (bv 64) tb) 255%nat),
    forall (TRF : @eq (list Z) (@map (bv 64) Z (@bv_unsigned 64) (@firstn (bv 64) (S (@length Z trc)) tb)) (@cons Z AMALLOC_PC trc)),
    forall (FRS : rw_cells asegs m4 (Z.add (@bv_unsigned 64 sp) (-72)) (@cons cell (C8 sp) (@cons cell (CB 8 junk2) (@cons cell (C8 s5) (@cons cell (C8 s4) (@cons cell (C8 s3) (@cons cell (C8 s2) (@cons cell (C8 s1) (@cons cell (C8 s0) (@cons cell (C8 ra) (@nil cell))))))))))),
    forall (UW4 : rw_cells asegs m4 (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (AR4 : @AREP rc (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m4),
    forall (RT' : arep_rt L m4),
    forall (I32' : rw_cells asegs m4 (Z.add AINSTANCE 32) (@cons cell (C8 (Z_to_bv 64 (al_space_beg L))) (@nil cell))),
    forall (I48' : rw_cells asegs m4 (Z.add AINSTANCE 48) (@cons cell (C8 (Z_to_bv 64 (Z.add (al_space_beg L) K_SPACE_SIZE))) (@nil cell))),
    forall (I64' : rw_cells asegs m4 (Z.add AINSTANCE 64) (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (I72' : rw_cells asegs m4 (Z.add AINSTANCE 72) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))),
    forall (I112' : rw_cells asegs m4 (Z.add AINSTANCE 112) (@cons cell (C8 (Z_to_bv 64 (a_nres st))) (@cons cell (C8 (Z_to_bv 64 (a_nsec st))) (@nil cell)))),
    forall (I680' : rw_cells asegs m4 (Z.add AINSTANCE 680) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (I984' : rw_cells asegs m4 (Z.add AINSTANCE 984) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (I40' : rw_cells asegs m4 (Z.add AINSTANCE 40) (@cons cell (C4 (Z_to_bv 64 4294967295)) (@nil cell))),
    forall (I56' : rw_cells asegs m4 (Z.add AINSTANCE 56) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (T0' : rw_cells asegs m4 (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (sj4 : list (bv 64)),
    forall (STATS' : u64arr asegs m4 (Z.add (al_t L) 2800) sj4),
    forall (LSJ' : @eq nat (@length (bv 64) sj4) ASTATS_WORDS),
    forall (HS' : ah_sec (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m4),
    forall (HD' : ah_depot (@AH rc DI AQ (@ASEC_of rc) AFK) L m4),
    forall (HRO' : arelro m4),
    forall (Q1' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 260) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (Q2' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 144) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (Q3' : rw_cells asegs m4 AddrAS.d__ZN14__interception11real_memchrE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memchr)) (@nil cell))),
    forall (RT3' : arep_rt3 m4),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (order : list achunk),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (U64 : u64arr asegs m4 (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m4 (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (i : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order i) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m4 ch (Z.of_nat i) lv))),
    forall (J80 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 80) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))),
    forall (srt : bv 8),
    forall (J128 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 128) (@cons cell (C1 srt) (@nil cell))),
    forall (jstats : list (bv 8)),
    forall (J136 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 136) (@cons cell (CB (Z.to_nat 32) jstats) (@nil cell))),
    forall (jbsl : list (bv 8)),
    forall (J168 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 168) (@cons cell (CB (Z.to_nat 512) jbsl) (@nil cell))),
    forall (J681 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 681) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (jglob : list (bv 8)),
    forall (J704 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 704) (@cons cell (CB (Z.to_nat 16) jglob) (@nil cell))),
    forall (PZ : aprim0 L m4),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m4),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (GPG' : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (GOT' : rw_cells asegs m4 GOT_CFLAGS (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer21common_flags_dont_useE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d___asan_shadow_memory_dynamic_address)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemBegE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemEndE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan11kHighMemEndE)) (@nil cell)))))))),
    forall (GOT80' : rw_cells asegs m4 (Z.add AddrAS.sec_got_lo 128) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN14__interception11real_memsetE)) (@nil cell))),
    forall (RIC' : rw_cells asegs m4 AddrAS.a___asan_memcpy_1 (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan21replace_intrin_cachedE)) (@nil cell))),
    forall (LS1' : rw_cells asegs m4 AddrAS.a__ZN6__lsan18EnableInThisThreadEv_1 (@cons cell (C8 (Z_to_bv 64 16)) (@nil cell))),
    forall (REAL' : rw_cells asegs m4 AddrAS.d__ZN14__interception11real_memcpyE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memcpy)) (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memset)) (@nil cell)))),
    forall (IMAX4' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))))),
    forall (FLG5' : rw_cells asegs m4 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE (@cons cell (C4 (Z_to_bv 64 4294967295)) (@cons cell (C4 (Z_to_bv 64 256)) (@cons cell (C4 (Z_to_bv 64 1024)) (@cons cell (C4 (Z_to_bv 64 16)) (@cons cell (C4 (Z_to_bv 64 2048)) (@nil cell))))))),
    forall (FLG' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 44) (@cons cell (C4 (Z_to_bv 64 4096)) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 190)) (@nil cell))))),
    forall (HPP' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 85) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (SHB' : rw_cells asegs m4 AddrAS.d___asan_shadow_memory_dynamic_address (@cons cell (C8 (Z_to_bv 64 Shadow.KLOW)) (@nil cell))),
    forall (CANP' : rw_cells asegs m4 AddrAS.d__ZN6__asanL17can_poison_memoryE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TI' : rw_cells asegs m4 AddrAS.d__ZN6__asanL14tsd_key_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TK' : rw_cells asegs m4 AddrAS.d__ZN6__asanL7tsd_keyE (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (INI2' : rw_cells asegs m4 AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))),
    forall (LAY' : rw_cells asegs m4 AddrAS.d__ZN6__asan11kHighMemEndE (@cons cell (C8 (Z_to_bv 64 (Z.sub Shadow.KEND 1))) (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))))),
    forall (MCS' : rw_cells asegs m4 AddrAS.d__ZN6__asanL19malloc_context_sizeE (@cons cell (C4 (Z_to_bv 64 30)) (@nil cell))),
    forall (OOM3' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (PGC' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizer14PageSizeCachedE (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (HK2' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell)))),
    forall (CF8' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 32) (@cons cell (C8 (Z_to_bv 64 128849084416)) (@nil cell))),
    forall (CF34' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 34) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (CSMT' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 120) (@cons cell (C8 (Z_to_bv 64 18446744073709551615)) (@nil cell))),
    forall (T88' : rw_cells asegs m4 ATP88 (@cons cell (C8 (Z_to_bv 64 ATSD)) (@nil cell))),
    forall (TSD' : rw_cells asegs m4 ATSD (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (LS2' : rw_cells asegs m4 (Z.add ATP 16) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT8' : rw_cells asegs m4 (Z.add (al_ctx L) 8) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT' : rw_cells asegs m4 (Z.add (al_ctx L) 152) (@cons cell (C8 (Z_to_bv 64 (al_t L))) (@nil cell))),
    forall (TTctx' : rw_cells asegs m4 (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (TT' : rw_cells asegs m4 (Z.add (al_t L) 8) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell)))),
    forall (MTX : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 680) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (jslot : list (bv 8)),
    forall (JSL : forall _ : Z.lt (a_nsec st) (a_nres st), rw_cells asegs m4 (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (@cons cell (CB 8 jslot) (@nil cell))),
    forall (R11' : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE)) (@nil cell)))),
    forall (R12' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.a_fmt_fp_3 38632))) (@nil cell))),
    forall (R11h : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (NAMEP : rw_cells asegs m4 (Z.add GOT_PGSZ 8) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE)) (@nil cell))),
    forall (I64x : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 64) (@cons cell (C8 (Z_to_bv 64 4096)) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))))),
    forall (LC4 : large_cells (al_ctx L) (al_t L) (al_ptr_array L) m4),
    forall (FROK : forall (a : Z) (_ : @eq bool (@sfresh rc RESV st n a) true), and (@ablk rc a (Z.add a ms)) (and (Z.le (Z.add a ms) (@ATOP rc)) (and (or (Z.le (Z.add a ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) a)) (and (or (Z.le (Z.add a ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 4096) a)) (and (or (Z.le (Z.add a ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) a)) (fill_at m4 (shad a) (Z.div ms 8) 0)))))),
    forall (a nres' : Z) (RNG' : footprint) (m1 m' : forall _ : bv 64, option (bv 8)) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : bv 64) (_ : @eq bool (@sfresh rc RESV st n a) true) (_ : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (@bv_unsigned 64 sp) 2320) (Z.sub (@bv_unsigned 64 sp) 2272)) (@nil (prod Z Z))) m4 m1) (_ : wmono asegs m4 m1) (_ : @large_post rc RNG (Z_to_bv 64 (Z.sub (@bv_unsigned 64 sp) 2320)) a n (al_ctx L) (al_t L) (al_ptr_array L) (a_nres st) (a_nsec st) nres' lo m1 RNG' m') (_ : stk asegs m' lo (Z.sub (@bv_unsigned 64 sp) 2272)), @implF node asegs (at_nodeA asegs) fstepS (exc (prod astate (option BinNums.N))) RNG' (@aembed (@ATOP rc) (prod astate (option BinNums.N)) (@poison0 (prod astate (option BinNums.N)) (Z.add (Z.add a PG) (rz_size n)) (Z.land n (Z.lnot 7)) (@aret (prod astate (option BinNums.N)) (@pair astate (option BinNums.N) (st_sec st nres' a ms n) (@Some BinNums.N (a_next st)))))) (@epostF (prod astate (option aptr)) (fun r RNG' ms' => @amalloc_post rc CI (@AHEAP_P rc (@AH rc DI AQ (@ASEC_of rc) AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m r RNG' ms' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem ms'))) (MS (mkR (Z_to_bv 64 (Z.add AddrAS.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb 672)) (Z_to_bv 64 (Z.add (@bv_unsigned 64 spA) (-128))) gp tp t0' t1' t2' (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 (Z.add a 4096)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 8) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n) (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 (Z.add (@bv_unsigned 64 sp) (-2128))) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 (al_t L)) (Z_to_bv 64 1) t3' t4' t5' t6') F (Z_to_bv 64 (Z.add AddrAS.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb 672)) fc (@None (bv 64)) m' (seg_rom asegs)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st LB n lo tr RESV PRIM ALO RIMG RT4 RCTX RNO RSTO RRI RFK RSFK RDTLS RCLS RPA RSECS RPSH X AR BL HFK MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK N trc ARM TRU LTRC SP47 NB RZ RSE RSR RSM NSE ms MSE MSR MSM WF RT INST T0 T40 CACHES CSTATS sj STATS LSJ UNW TFS TSH CLS HQ HS HD HRO RT2 AVL RT3 SBE PAE SAL SLO SHI PERC OUTC BUSY LIVE FRESH UNIQ CINIT SP1 SP2 SP3 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 OP D_t_p D_c_p kT TBND TBNDa TBNDb jT TIMG TIMGa TIMGb CTXi kC CBND CBNDa CBNDb NODi kN NBND NBNDa NBNDb STOi kR SBND SBNDa SBNDb OPi kP OPs OPsa OPsb OFKi kF OFKs OFKsa OFKsb RHI GPG GOT GOT80 RIC LS1 REAL IMAX4 FLG5 FLG HPP SHB CANP TI TK INI2 LAY MCS OOM3 PGC HK2 CF8 CF34 CSMT T88 TSD LS2 CT8 CT INI1 RSS IMAX3 TTctx TT ARNG0 RCTX4 SPR spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i fr0 junk2 tb m4 HspA MU4 WM4 MI4 ST4 FRa FR16 SS TB LTB TRF FRS UW4 AR4 RT' I32' I48' I64' I72' I112' I680' I984' I40' I56' T0' sj4 STATS' LSJ' HS' HD' HRO' Q1' Q2' Q3' RT3' WFS order PO U64 JK PER J80 srt J128 jstats J136 jbsl J168 J681 jglob J704 PZ SHZ WP WR WL WB WF1 WD GPG' GOT' GOT80' RIC' LS1' REAL' IMAX4' FLG5' FLG' HPP' SHB' CANP' TI' TK' INI2' LAY' MCS' OOM3' PGC' HK2' CF8' CF34' CSMT' T88' TSD' LS2' CT8' CT' TTctx' TT' MTX jslot JSL R11' R12' R11h NAMEP I64x LC4 FROK.
    pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSB). fold ms in MSB.
    intros a nres' RNG' m1 m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HF MU1 WM1 LP STc.
    pose proof (valid_geo L RESV st n a N PRIM HF ROK) as (AAL & AHI0 & ACE & MSP & _). fold ms in ACE, MSP.
    destruct (ablk_int _ _ AHI0) as (kA & ABND & ABNDa & ABNDb & ABNDc & ABNDd). pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSBx). fold ms in MSBx.    
    destruct (ablk_shad_int _ _ AHI0 ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSBx; lia)) as (kS & ASD & ASDa & ASDb & SA1 & SA3).     unfold K_HIGH_MEM in AHI0.
    pose proof (valid_clear L RESV st n a N PRIM HF ROK) as VC. fold ms in VC. pose proof VC as (C_t & C_c & C_r & C_p & C_n & C_s & C_f & C_d).
    unfold large_post in LP. cbv zeta in LP. fold ms in LP.
    destruct LP as (FPLE & BW & _ & _ & _ & MUL & WML & MIL & STL & HDRP & ZB & SHF1 & SHZ0 & SHF2 & RCH & RSCH & INS & SRT & JST & JBS & MTX9 & JGL
                    & [sj9 [STATS9 LSJ9]] & PAS & DISJ & NRB' & LC').
    rewrite unsigned_lit in MUL, STL by (clear -SPR LO BOT STK3; unfold AMALLOC_STACK in *; lia).
    unfold AINSTANCE in MUL.
    assert (NR' : (a_nsec st <> a_nres st /\ nres' = a_nres st)
                  \/ (a_nsec st = a_nres st /\ nres' = a_nres st + 16384
                      /\ rw_cells asegs m' (al_ptr_array L + 8 * a_nres st + 8) [CB (Z.to_nat (131072 - 8)) (repeat (Z_to_bv 8 0) (Z.to_nat (131072 - 8)))])).
    { destruct DISJ as [D|(D1 & D2 & D3 & _)]; [left; exact D| right; split; [exact D1| split; [exact D2| exact D3]]]. }
    assert (RPA' : rng RNG' (al_ptr_array L) (8 * nres')).
    { destruct DISJ as [[_ ->]|(D1 & -> & _ & RPC)]; [eapply rng_fp_le; [exact FPLE| exact RPA]|].
      replace (8 * (a_nres st + 16384)) with (8 * a_nres st + 131072) by (clear; lia).
      apply rng_merge; [exact BW| clear -WB; lia| clear; lia| eapply rng_fp_le; [exact FPLE| exact RPA]| exact RPC]. }
    clear DISJ.
    assert (WTF : wt_facts L (bv_unsigned sp) lo a ms (a_nsec st) (a_nres st) nres').
    { unfold wt_facts. assert (NSX : 0 <= a_nsec st /\ a_nsec st + 1 <= nres' /\ a_nres st <= nres') by (destruct NR' as [(A1 & A2)|(A1 & A2 & _)]; clear -A1 A2 WB; lia).
      repeat lazymatch goal with |- _ /\ _ => split end; try assumption; try (clear -NSX NRB' WB LO BOT STK3; unfold AMALLOC_STACK in *; lia). }
     
    set (WS := ((bv_unsigned sp - 2816, bv_unsigned sp - 2272) ::    
                (a, a + ms) :: (shad a, shad a + ms / 8) :: (AddrAS.d__ZN6__asanL8instanceE + 112, AddrAS.d__ZN6__asanL8instanceE + 720)
                :: (al_t L + 2800, al_t L + 3168) :: (al_ptr_array L + 8 * a_nsec st, al_ptr_array L + 8 * a_nsec st + 8)
                :: (al_ptr_array L + 8 * a_nres st, al_ptr_array L + 8 * nres') :: nil)%Z).
    assert (MUS : munch WS m4 m').
    { subst WS. eapply munch_trans; [eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MUL]]; unfold sub_fp; cbn [outside]; clear; intros q Hq; lia. }
    assert (WMS : wmono asegs m4 m') by (eapply wmono_trans; [exact WM1| exact WML]).
    assert (MUT : munch (List.filter nonempty (WT L (bv_unsigned sp) a ms (a_nsec st) (a_nres st) nres')) m4 m').
    { apply munch_filter_nonempty. eapply munch_weaken; [| exact MUS]. subst WS. unfold WT, sub_fp, AINSTANCE. cbn [outside]. clear. intros q Hq. lia. }
     
    pose proof (KT_rt L _ lo a ms _ _ _ WTF m4 m' MUT WMS RT') as RTL.
    pose proof (KT_rt2 L _ lo a ms _ _ _ WTF m4 m' MUT WMS (conj Q1' (conj Q2' Q3'))) as RT2L.
    pose proof (KT_rt3 L _ lo a ms _ _ _ WTF m4 m' MUT WMS RT3') as RT3L.
    pose proof (KT_relro L _ lo a ms _ _ _ WTF m4 m' MUT HRO') as HROL.
    pose proof (premap_of_rt' L m' RTL RT2L RT3L) as PMC.
    pose proof RTL as RT0.
    destruct RT0 as (_ & _ & _ & _ & LS1L & _ & _ & _ & FLGL & HPPL & _ & _ & _ & _ & _ & _ & _ & _ & _ & HK2L & _ & _ & _ & _ & _ & LS2L & CT8L & _).
    pose proof HK2L as HKL. rw_split HKL 1%nat HK1L HKx. clear HKx.
    destruct LC' as (_ & PCL & _ & _ & TIL & TKL & T88L & TSDL & CTL & I64L).
    pose proof I64L as I64h. rw_split I64h 1%nat I64a I64b. clear I64b.
    assert (I32L : rw_cells asegs m' (AddrAS.d__ZN6__asanL8instanceE + 0x20) [C8 (Z_to_bv 64 (al_space_beg L))]).
    { eapply cells_frame; [exact I32'| exact MUT| exact WMS|]. cbn. eapply KT_img; [exact WTF| | | | |]; clear; unfold AIMG_HI, AINSTANCE; lia. }
    assert (TTL : rw_cells asegs m' (al_t L) [C8 (Z_to_bv 64 (al_ctx L))]).
    { eapply cells_frame; [exact TTctx'| exact MUT| exact WMS|]. cbn. eapply KT_t; [exact WTF| | |]; clear; lia. }
    assert (DEPL : ADEPOT DI L m').
    { pose proof (hd_frame _ HL L m4 m' WS) as HDF. cbn [ah_depot AH] in HDF. apply HDF; [exact HD'| exact MUS| exact WMS|].
      subst WS. pose proof (ad_nodes_ptr L ALO) as D_n_p. pose proof (ad_store_ptr L ALO) as D_s_p. unfold adisj in D_n_p, D_s_p. ub DL7. ub DL8.
       
      clear -Y Y0 SPR LO BOT STK3 AHI0 ACE TL1 DL1 DL2 DL4 DL5 OP WB NRB' C_n C_s D_n_p D_s_p SA1 SA3 WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd ASD ASDa ASDb.
      unfold wt_facts, AMALLOC_STACK in *.
      repeat (apply Forall_cons; [shelve|]). apply Forall_nil. Unshelve.
      all: cbn [fst snd]; intros x Hx.
      lia. lia. lia. lia. lia. lia. lia. }
    subst WS.
     
    xport FRa MUS WMS ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport FR16 MUS WMS ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport SS MUS WMS ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport TB MUS WMS ltac:(rewrite LTB; clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport FRS MUS WMS ltac:(clear -SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
    xport UW4 MUS WMS ltac:(ub D_t_p; clear -Y SPR LO BOT STK3 AHI0 ACE TL1 TL2 OP WB NRB' WTF C_t TBND TBNDa TBNDb TIMG TIMGa TIMGb OPs OPsa OPsb OPi ABND ABNDa ABNDb ABNDc ABNDd; unfold wt_facts, AMALLOC_STACK in *; rewrite shad_div; unfold ASHOFF; Z.div_mod_to_equations; dlia).
     
    pose proof (ao_res L ALO) as ORS. unfold aobj in ORS. pose proof (ao_space L ALO) as RSP.
    assert (DJSB : a + ms <= al_space_beg L \/ al_space_beg L + 137438953472 <= a) by (clear -C_r RSP; lia).
    apply (rng_fp_le _ _ _ _ FPLE) in RIMG. 
    assert (RSTK' : rng RNG' lo (bv_unsigned sp - lo)) by (eapply rng_fp_le; [exact FPLE| exact RSTK]).
    assert (RCTX' : rng RNG' (al_ctx L) 4096) by (eapply rng_fp_le; [exact FPLE| exact RCTX4]).
    assert (RT4' : rng RNG' (al_t L) 4096) by (eapply rng_fp_le; [exact FPLE| exact RT4]).
    assert (RNO' : rng RNG' (al_nodes L) 1048576) by (eapply rng_fp_le; [exact FPLE| exact RNO]).
    assert (RSTO' : rng RNG' (al_store L) 8388608) by (eapply rng_fp_le; [exact FPLE| exact RSTO]).
    replace (a + PG + rz_size n) with (a + 6144) by (unfold PG; rewrite RZ; clear; lia).
     
    eapply (malloc_tail_sec DI PR L RNG' _ _ _ ra sp gp tp spA t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
              s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s0A s1A s2A s3A s4A s5A s0i F fc m' n (al_t L) a ms (a_nsec st) (al_space_beg L) lo
              (1 + Z.of_nat (length trc)) fr0 junk2 tb trc).
    all: try lazymatch goal with
         | |- forall x, _ => first [exact HROL | idtac]
         | |- iclr _ _ => assumption | |- sclr _ _ => assumption | |- ablk _ _ => assumption    
         | |- stk _ _ _ _ => exact STc
         | |- bv_unsigned _ = _ => exact HspA
         | |- mem_inv _ _ => exact MIL
         | |- poison_cells _ => exact PCL
         | |- premap_cells _ => exact PMC
         | |- ADEPOT _ _ _ => exact DEPL
         | |- @eq word _ _ => first [reflexivity | exact TP | exact HspA]
         | |- @eq bool _ _ => exact PRIM
         | |- @eq nat _ _ => first [exact LTB | exact LSJ9]
         | |- u64arr _ _ _ _ => exact TB
         | |- exists sjx, _ => exists sj9; split; [exact STATS9| exact LSJ9]
         | |- map _ _ = _ => exact TRF
         | |- In _ _ => exact TRU
         | |- fill_at _ (shad _) 512 _ => exact SHF1
         | |- fill_at _ (shad _ + 512) _ 0 => exact SHZ0
         | |- fill_at _ _ _ _ => exact SHF2
         | |- rw_cells _ _ (shad _) _ => idtac
         | |- rw_cells _ _ _ [C8 _; C8 _; C8 _; C8 _; CB _ _] => exact HDRP
         | |- rw_cells _ _ (_ + 4096) [CB _ _] => exact ZB
         | |- rw_cells _ _ _ [C8 (Z_to_bv 64 (al_space_beg _))] => exact I32L
         | |- rw_cells _ _ _ [C8 (Z_to_bv 64 4096)] => exact I64a
         | |- rw_cells _ _ (al_t _) _ => exact TTL
         | |- rw_cells _ _ _ _ => assumption
         | |- rng _ _ _ => first [assumption | exact RCH | exact RSCH]
         | |- _ \/ _ => first [exact DJSB | exact C_t | exact C_n | exact C_s | clear -C_c; lia | unboxed CL5 | unboxed DL7 | unboxed DL8 | unboxed DL9 | unboxed DL10]
         | |- _ = sec_map_size _ => reflexivity
         end.
    all: try lazymatch goal with
         | |- forall x, _ => idtac
         | |- _ => clear -SPR LO BOT STK3 SP47 AAL AHI0 ACE TL1 TL2 TL3 CL1 CL2 CL3 DL1 DL2 DL3 DL4 DL5 DL6 SP1 SP2 SP4 N LTRC TBND TBNDa TBNDb TIMG TIMGa TIMGb CBND CBNDa CBNDb CTXi NBND NBNDa NBNDb NODi SBND SBNDa SBNDb STOi ABND ABNDa ABNDb ABNDc ABNDd;
                unfold AIMG_HI, AMALLOC_STACK, K_SPACE_SIZE, K_SPACE_EXTRA in *; lia
         end.
    all: match goal with |- forall x, _ => idtac | |- ?G => idtac "REMTS" G end.
     
    exact (amalloc_sec_post L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st LB n lo tr RESV PRIM ALO RNG' RIMG RT4 RCTX RNO RSTO RRI RFK RSFK RDTLS RCLS RPA RSECS RPSH X AR BL HFK MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK N trc ARM TRU LTRC SP47 NB RZ RSE RSR RSM NSE MSE MSR MSM WF RT INST T0 T40 CACHES CSTATS sj STATS LSJ UNW TFS TSH CLS HQ HS HD HRO RT2 AVL RT3 SBE PAE SAL SLO SHI PERC OUTC BUSY LIVE FRESH UNIQ CINIT SP1 SP2 SP3 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 OP D_t_p D_c_p kT TBND TBNDa TBNDb jT TIMG TIMGa TIMGb CTXi kC CBND CBNDa CBNDb NODi kN NBND NBNDa NBNDb STOi kR SBND SBNDa SBNDb OPi kP OPs OPsa OPsb OFKi kF OFKs OFKsa OFKsb RHI GPG GOT GOT80 RIC LS1 REAL IMAX4 FLG5 FLG HPP SHB CANP TI TK INI2 LAY MCS OOM3 PGC HK2 CF8 CF34 CSMT T88 TSD LS2 CT8 CT INI1 RSS IMAX3 TTctx TT ARNG0 RCTX4 SPR spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i fr0 junk2 tb m4 HspA MU4 WM4 MI4 ST4 m' FRa FR16 SS TB LTB TRF FRS UW4 AR4 RT' I32' I48' I64' I72' I112' I680' I984' I40' I56' T0' sj4 STATS' LSJ' HS' HD' HRO' Q1' Q2' Q3' RT3' WFS order PO U64 JK PER J80 srt J128 jstats J136 jbsl J168 J681 jglob J704 PZ SHZ WP WR WL WB WF1 WD GPG' GOT' GOT80' RIC' LS1' REAL' IMAX4' FLG5' FLG' HPP' SHB' CANP' TI' TK' INI2' LAY' MCS' OOM3' PGC' HK2' CF8' CF34' CSMT' T88' TSD' LS2' CT8' CT' TTctx' TT' MTX jslot JSL R11' R12' R11h NAMEP I64x LC4 FROK a nres' m1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HF MU1 WM1 FPLE BW MUL WML MIL STL HDRP ZB SHF1 SHZ0 SHF2 RCH RSCH INS SRT JST JBS MTX9 JGL sj9 STATS9 LSJ9 PAS NRB' PCL TIL TKL T88L TSDL CTL I64L STc AAL AHI0 ACE MSP kA ABND ABNDa ABNDb ABNDc ABNDd kS ASD ASDa ASDb SA1 SA3 VC C_t C_c C_r C_p C_n C_s C_f C_d NR' RPA' WTF MUS WMS MUT RTL RT2L RT3L HROL PMC LS1L FLGL HPPL HK2L LS2L CT8L HK1L I64a I32L TTL DEPL ORS RSP DJSB RSTK' RCTX' RT4' RNO' RSTO').
  Qed.

   
  Local Lemma amalloc_sec_calloc :
    forall (L : alayout),
    forall (RNG : footprint),
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : bv 64),
    forall (F : bvmap 5 (bv 64)),
    forall (fc : bv 32),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (n lo : Z),
    forall (tr : list Z),
    forall (RESV : list (prod Z Z)),
    forall (PRIM : @eq bool (is_primary n) false),
    forall (ALO : @alayout_ok rc L),
    forall (RIMG : rng RNG 65536 (Z.sub AddrAS.img_hi 65536)),
    forall (RT4 : rng RNG (al_t L) 4096),
    forall (RCTX : rng RNG (al_ctx L) 65536),
    forall (RNO : rng RNG (al_nodes L) 1048576),
    forall (RSTO : rng RNG (al_store L) 8388608),
    forall (RRI : rng RNG (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA),
    forall (RFK : rng RNG (al_fake L) 11571200),
    forall (RSFK : rng RNG (shad (al_fake L)) (shlen 11571200)),
    forall (RDTLS : rng RNG (al_dtls L) 4096),
    forall (RCLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), let r := get_cls st c in and (rng RNG (aregion L c) (c_mapped_user r)) (and (rng RNG (shad (aregion L c)) (shlen (c_mapped_user r))) (and (rng RNG (afreearr L c) (c_mapped_free_array r)) (rng RNG (shad (afreearr L c)) (shlen (c_mapped_free_array r)))))),
    forall (RPA : rng RNG (al_ptr_array L) (Z.mul 8 (a_nres st))),
    forall (RSECS : RSEC (sec_chunks_of st) RNG),
    forall (RPSH : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), rng RNG (Z.sub (shad (aregion L c)) 4096) (Z.add (shlen UWIN) 4096)),
    forall (X : aconc),
    forall (AR : @AREP rc (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : ah_fake (@AH rc DI AQ (@ASEC_of rc) AFK) L LB m),
    forall (MI : mem_inv asegs m),
    forall (ST : stk asegs m lo (@bv_unsigned 64 sp)),
    forall (BOT : Z.le (Z.add (@ATOP rc) 4096) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) AMALLOC_STACK)),
    forall (TP : @eq (bv 64) tp (Z_to_bv 64 ATP)),
    forall (Ha0 : @eq (bv 64) a0 (Z_to_bv 64 n)),
    forall (NR : and (Z.le 1 n) (Z.le n AREQMAX)),
    forall (AUNW : aunw m L RNG lo AMALLOC_PC sp s0 ra tr),
    forall (S0NE : not (@eq Z (@bv_unsigned 64 s0) (Z.add (@bv_unsigned 64 sp) 8))),
    forall (RA4 : Z.le 4096 (@bv_unsigned 64 ra)),
    forall (RANE : not (@eq Z (@bv_unsigned 64 ra) AMALLOC_PC)),
    forall (SP16 : @eq Z (Z.modulo (@bv_unsigned 64 sp) 16) 0),
    forall (RSTK : rng RNG lo (Z.sub (@bv_unsigned 64 sp) lo)),
    forall (ROK : aresv_ok L RESV),
    forall (N : and (Z.le 1 n) (Z.le n AREQMAX)),
    forall (trc : list Z),
    forall (ARM : or (and (Z.lt (Z.add (@bv_unsigned 64 sp) 16) (al_top L)) (and (uchain m (al_top L) AMALLOC_PC (@bv_unsigned 64 sp) (@bv_unsigned 64 s0) 28 tr) (and (le (@length Z tr) 28) (and (@eq (list Z) trc (@cons Z (@bv_unsigned 64 ra) tr)) (rng RNG lo (Z.sub (al_top L) lo)))))) (and (Z.le (al_top L) (Z.add (@bv_unsigned 64 sp) 16)) (and (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 47)) (@eq (list Z) trc (@nil Z))))),
    forall (TRU : @In (list Z) (@cons Z AMALLOC_PC trc) (al_U L)),
    forall (LTRC : le (@length Z trc) 29),
    forall (SP47 : Z.lt (@bv_unsigned 64 sp) (Z.pow 2 47)),
    forall (NB : Z.lt 64512 n),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (RSE : @eq Z (rounded_size n) (Z.mul (Z.div (Z.add n 7) 8) 8)),
    forall (RSR : and (Z.le n (rounded_size n)) (Z.le (rounded_size n) (Z.add n 7))),
    forall (RSM : @eq Z (Z.modulo (rounded_size n) 8) 0),
    forall (NSE : @eq Z (needed_size n) (Z.add (rounded_size n) 4096)),
    let ms : Z := sec_map_size n in
    forall (MSE : @eq Z ms (Z.add (Z.mul (Z.div (Z.add (needed_size n) 4095) 4096) 4096) 4096)),
    forall (MSR : and (Z.le (Z.add (needed_size n) 4096) ms) (Z.le ms (Z.add (needed_size n) 8191))),
    forall (MSM : @eq Z (Z.modulo ms 4096) 0),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (sj : list (bv 64)),
    forall (STATS : u64arr asegs m (Z.add (al_t L) 2800) sj),
    forall (LSJ : @eq nat (@length (bv 64) sj) ASTATS_WORDS),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : ah_quar (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (HS : ah_sec (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m),
    forall (HD : ah_depot (@AH rc DI AQ (@ASEC_of rc) AFK) L m),
    forall (HRO : arelro m),
    forall (RT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (SBE : @eq Z (a_space_beg st) (al_space_beg L)),
    forall (PAE : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (SAL : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SLO : Z.le Shadow.KHIGH (al_space_beg L)),
    forall (SHI : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (PERC : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), let r := get_cls st c in let xc := x_cls X c in let S := size_of_class c in and (and (Z.le 0 (c_allocated_user r)) (Z.le (c_allocated_user r) (c_mapped_user r))) (and (and (Z.le (c_mapped_user r) K_FREEARR_OFF) (Z.le (Z.add (c_mapped_user r) 64) UWIN)) (and (@eq Z (Z.modulo (c_allocated_user r) S) 0) (and (@eq Z (Z.modulo (c_mapped_user r) K_USER_MAP) 0) (and (Z.le 0 (c_num_freed r)) (and (and (Z.le (Z.mul 4 (c_num_freed r)) (c_mapped_free_array r)) (Z.le (c_mapped_free_array r) K_FREEARR_MAX)) (and (@eq Z (Z.modulo (c_mapped_free_array r) K_FREEARR_MAP) 0) (and (@eq Z (Z.of_nat (@length Z (xc_free xc))) (c_num_freed r)) (and (@eq Z (Z.of_nat (@length Z (xc_cache xc))) (c_count r)) (and (and (Z.le 0 (c_count r)) (Z.le (c_count r) (max_count st c))) (and (@List.NoDup Z (@app Z (xc_free xc) (@app Z (xc_cache xc) (busy_slots X c)))) (forall (k : Z) (_ : @In Z k (@app Z (xc_free xc) (@app Z (xc_cache xc) (busy_slots X c)))), and (Z.le 0 k) (Z.lt k (ndist st c)))))))))))))),
    forall (OUTC : forall (c : Z) (_ : not (and (Z.le 1 c) (Z.lt c K_NUM_CLASSES))), @eq aclass (get_cls st c) aclass0),
    forall (BUSY : forall (b : xbusy) (_ : @In xbusy b (x_busy X)), and (and (Z.le 1 (xb_class b)) (Z.lt (xb_class b) K_NUM_CLASSES)) match xb_st b with | BLive p => and (and (Z.le 1 (xb_n b)) (Z.le (xb_n b) AREQMAX)) (and (Z.le (Z.add (rounded_size (xb_n b)) (rz_size (xb_n b))) (size_of_class (xb_class b))) (and (and (Z.le 0 (xb_b1 b)) (Z.lt (xb_b1 b) 256)) (and (@eq Z (Z.land (xb_b1 b) 3) 1) (and (and (Z.le 0 (xb_ctx b)) (Z.lt (xb_ctx b) (Z.pow 2 31))) (@eq (option achunk) (@lookup aptr achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CPrim (xb_class b) (xb_n b)))))))) | BQuar => and (and (Z.le 1 (xb_n b)) (Z.le (xb_n b) AREQMAX)) (and (Z.le (Z.add (rounded_size (xb_n b)) (rz_size (xb_n b))) (size_of_class (xb_class b))) (and (and (Z.le 0 (xb_b1 b)) (Z.lt (xb_b1 b) 256)) (and (@eq Z (Z.land (xb_b1 b) 3) 1) (and (Z.le 0 (xb_ctx b)) (Z.lt (xb_ctx b) (Z.pow 2 31)))))) | BBatch => @eq Z (xb_class b) K_BATCH_CLASS end),
    forall (LIVE : forall (p : aptr) (c n : Z) (_ : @eq (option achunk) (@lookup aptr achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk (CPrim c n))), @ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) (BLive p)) (and (@eq Z (xb_class b) c) (@eq Z (xb_n b) n))))),
    forall (FRESH : forall (p : BinNums.N) (ch : achunk) (_ : @eq (option achunk) (@lookup BinNums.N achunk (@gmap BinNums.N numbers.N.eq_dec N_countable achunk) (@gmap_lookup BinNums.N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)), N.lt p (a_next st)),
    forall (UNIQ : forall (b1 b2 : xbusy) (_ : @In xbusy b1 (x_busy X)) (_ : @In xbusy b2 (x_busy X)) (_ : @eq bstate (xb_st b1) (xb_st b2)) (_ : @ex aptr (fun p : aptr => @eq bstate (xb_st b1) (BLive p))), @eq xbusy b1 b2),
    forall (CINIT : forall _ : not (@eq (list xbusy) (x_busy X) (@nil xbusy)), @eq bool (a_cinit st) true),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (OP : and (@eq Z (Z.modulo (al_ptr_array L) 4096) 0) (and (Z.le 4096 (al_ptr_array L)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)) (and (sclr (al_ptr_array L) 8388608) (iclr (al_ptr_array L) 8388608))))),
    forall (D_t_p : boxed (or (Z.le (Z.add (al_t L) 4096) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_t L)))),
    forall (D_c_p : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_ctx L)))),
    forall (kT : Z),
    forall (TBND : and (Z.le 0 kT) (Z.le kT 1)),
    forall (TBNDa : Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))),
    forall (TBNDb : Z.le (Z.mul 17594333495296 kT) (al_t L)),
    forall (jT : Z),
    forall (TIMG : and (Z.le 0 jT) (Z.le jT 1)),
    forall (TIMGa : Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))),
    forall (TIMGb : Z.le (Z.mul AddrAS.img_hi jT) (al_t L)),
    forall (CTXi : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (Z.le 0 kC) (Z.le kC 1)),
    forall (CBNDa : Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))),
    forall (CBNDb : Z.le (Z.mul 17594333495296 kC) (al_ctx L)),
    forall (NODi : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (Z.le 0 kN) (Z.le kN 1)),
    forall (NBNDa : Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))),
    forall (NBNDb : Z.le (Z.mul 17594333495296 kN) (al_nodes L)),
    forall (STOi : Z.le AddrAS.img_hi (al_store L)),
    forall (kR : Z),
    forall (SBND : and (Z.le 0 kR) (Z.le kR 1)),
    forall (SBNDa : Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kR 18446744073709551616))),
    forall (SBNDb : Z.le (Z.mul 17594333495296 kR) (al_store L)),
    forall (OPi : Z.le AddrAS.img_hi (al_ptr_array L)),
    forall (kP : Z),
    forall (OPs : and (Z.le 0 kP) (Z.le kP 1)),
    forall (OPsa : Z.le (Z.add (al_ptr_array L) 8388608) (Z.add 2147446784 (Z.mul kP 18446744073709551616))),
    forall (OPsb : Z.le (Z.mul 17594333495296 kP) (al_ptr_array L)),
    forall (OFKi : Z.le AddrAS.img_hi (al_fake L)),
    forall (kF : Z),
    forall (OFKs : and (Z.le 0 kF) (Z.le kF 1)),
    forall (OFKsa : Z.le (Z.add (al_fake L) 11571200) (Z.add 2147446784 (Z.mul kF 18446744073709551616))),
    forall (OFKsb : Z.le (Z.mul 17594333495296 kF) (al_fake L)),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (GPG : rw_cells asegs m GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (GOT : rw_cells asegs m GOT_CFLAGS (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer21common_flags_dont_useE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d___asan_shadow_memory_dynamic_address)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemBegE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemEndE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan11kHighMemEndE)) (@nil cell)))))))),
    forall (GOT80 : rw_cells asegs m (Z.add AddrAS.sec_got_lo 128) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN14__interception11real_memsetE)) (@nil cell))),
    forall (RIC : rw_cells asegs m AddrAS.a___asan_memcpy_1 (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan21replace_intrin_cachedE)) (@nil cell))),
    forall (LS1 : rw_cells asegs m AddrAS.a__ZN6__lsan18EnableInThisThreadEv_1 (@cons cell (C8 (Z_to_bv 64 16)) (@nil cell))),
    forall (REAL : rw_cells asegs m AddrAS.d__ZN14__interception11real_memcpyE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memcpy)) (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memset)) (@nil cell)))),
    forall (IMAX4 : rw_cells asegs m (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))))),
    forall (FLG5 : rw_cells asegs m AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE (@cons cell (C4 (Z_to_bv 64 4294967295)) (@cons cell (C4 (Z_to_bv 64 256)) (@cons cell (C4 (Z_to_bv 64 1024)) (@cons cell (C4 (Z_to_bv 64 16)) (@cons cell (C4 (Z_to_bv 64 2048)) (@nil cell))))))),
    forall (FLG : rw_cells asegs m (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 44) (@cons cell (C4 (Z_to_bv 64 4096)) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 190)) (@nil cell))))),
    forall (HPP : rw_cells asegs m (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 85) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (SHB : rw_cells asegs m AddrAS.d___asan_shadow_memory_dynamic_address (@cons cell (C8 (Z_to_bv 64 Shadow.KLOW)) (@nil cell))),
    forall (CANP : rw_cells asegs m AddrAS.d__ZN6__asanL17can_poison_memoryE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TI : rw_cells asegs m AddrAS.d__ZN6__asanL14tsd_key_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TK : rw_cells asegs m AddrAS.d__ZN6__asanL7tsd_keyE (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (INI2 : rw_cells asegs m AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))),
    forall (LAY : rw_cells asegs m AddrAS.d__ZN6__asan11kHighMemEndE (@cons cell (C8 (Z_to_bv 64 (Z.sub Shadow.KEND 1))) (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))))),
    forall (MCS : rw_cells asegs m AddrAS.d__ZN6__asanL19malloc_context_sizeE (@cons cell (C4 (Z_to_bv 64 30)) (@nil cell))),
    forall (OOM3 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (PGC : rw_cells asegs m AddrAS.d__ZN11__sanitizer14PageSizeCachedE (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (HK2 : rw_cells asegs m AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell)))),
    forall (CF8 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 32) (@cons cell (C8 (Z_to_bv 64 128849084416)) (@nil cell))),
    forall (CF34 : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 34) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (CSMT : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 120) (@cons cell (C8 (Z_to_bv 64 18446744073709551615)) (@nil cell))),
    forall (T88 : rw_cells asegs m ATP88 (@cons cell (C8 (Z_to_bv 64 ATSD)) (@nil cell))),
    forall (TSD : rw_cells asegs m ATSD (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (LS2 : rw_cells asegs m (Z.add ATP 16) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT8 : rw_cells asegs m (Z.add (al_ctx L) 8) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT : rw_cells asegs m (Z.add (al_ctx L) 152) (@cons cell (C8 (Z_to_bv 64 (al_t L))) (@nil cell))),
    forall (INI1 : rw_cells asegs m AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (RSS : rw_cells asegs m (Z.add AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE 2) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (IMAX3 : rw_cells asegs m (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@nil cell))))),
    forall (TTctx : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (TT : rw_cells asegs m (Z.add (al_t L) 8) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell)))),
    forall (ARNG0 : arng L RNG st),
    forall (RCTX4 : rng RNG (al_ctx L) 4096),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i : bv 64),
    forall (fr0 junk2 : list (bv 8)),
    forall (tb : list (bv 64)),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (HspA : @eq Z (@bv_unsigned 64 spA) (Z.sub (@bv_unsigned 64 sp) 2144)),
    forall (MU4 : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (@bv_unsigned 64 sp) 2320) (@bv_unsigned 64 sp)) (@cons (prod Z Z) (@pair Z Z (Z.add (al_t L) 3168) (Z.add (al_t L) 3169)) (@nil (prod Z Z)))) m m4),
    forall (WM4 : wmono asegs m m4),
    forall (MI4 : mem_inv asegs m4),
    forall (ST4 : stk asegs m4 lo (Z.sub (@bv_unsigned 64 sp) 2272)),
    forall (FRa : rw_cells asegs m4 (Z.sub (@bv_unsigned 64 sp) 2272) (@cons cell (CB 8 fr0) (@cons cell (C8 (Z_to_bv 64 1)) (@cons cell (C8 (Z_to_bv 64 16)) (@cons cell (C8 s11) (@cons cell (C8 s10) (@cons cell (C8 s9) (@cons cell (C8 s8) (@cons cell (C8 s7) (@cons cell (C8 s6) (@cons cell (C8 s5A) (@cons cell (C8 s4A) (@cons cell (C8 s3A) (@cons cell (C8 s2A) (@cons cell (C8 s1A) (@cons cell (C8 s0A) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f__ZN6__asan11asan_mallocEmPN11__sanitizer18BufferedStackTraceE 44))) (@nil cell)))))))))))))))))),
    forall (FR16 : rw_cells asegs m4 (Z.add (@bv_unsigned 64 sp) (-2144)) (@cons cell (C8 s0i) (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.f___interceptor_malloc 308))) (@nil cell)))),
    forall (SS : rw_cells asegs m4 (Z.add (@bv_unsigned 64 sp) (-2128)) (@cons cell (C8 (Z_to_bv 64 (Z.add (Z.add (@bv_unsigned 64 sp) (-2128)) 16))) (@cons cell (C8 (Z_to_bv 64 (Z.add 1 (Z.of_nat (@length Z trc))))) (@nil cell)))),
    forall (TB : u64arr asegs m4 (Z.add (Z.add (@bv_unsigned 64 sp) (-2128)) 16) tb),
    forall (LTB : @eq nat (@length (bv 64) tb) 255%nat),
    forall (TRF : @eq (list Z) (@map (bv 64) Z (@bv_unsigned 64) (@firstn (bv 64) (S (@length Z trc)) tb)) (@cons Z AMALLOC_PC trc)),
    forall (FRS : rw_cells asegs m4 (Z.add (@bv_unsigned 64 sp) (-72)) (@cons cell (C8 sp) (@cons cell (CB 8 junk2) (@cons cell (C8 s5) (@cons cell (C8 s4) (@cons cell (C8 s3) (@cons cell (C8 s2) (@cons cell (C8 s1) (@cons cell (C8 s0) (@cons cell (C8 ra) (@nil cell))))))))))),
    forall (UW4 : rw_cells asegs m4 (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (AR4 : @AREP rc (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m4),
    forall (RT' : arep_rt L m4),
    forall (I32' : rw_cells asegs m4 (Z.add AINSTANCE 32) (@cons cell (C8 (Z_to_bv 64 (al_space_beg L))) (@nil cell))),
    forall (I48' : rw_cells asegs m4 (Z.add AINSTANCE 48) (@cons cell (C8 (Z_to_bv 64 (Z.add (al_space_beg L) K_SPACE_SIZE))) (@nil cell))),
    forall (I64' : rw_cells asegs m4 (Z.add AINSTANCE 64) (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (I72' : rw_cells asegs m4 (Z.add AINSTANCE 72) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))),
    forall (I112' : rw_cells asegs m4 (Z.add AINSTANCE 112) (@cons cell (C8 (Z_to_bv 64 (a_nres st))) (@cons cell (C8 (Z_to_bv 64 (a_nsec st))) (@nil cell)))),
    forall (I680' : rw_cells asegs m4 (Z.add AINSTANCE 680) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (I984' : rw_cells asegs m4 (Z.add AINSTANCE 984) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (I40' : rw_cells asegs m4 (Z.add AINSTANCE 40) (@cons cell (C4 (Z_to_bv 64 4294967295)) (@nil cell))),
    forall (I56' : rw_cells asegs m4 (Z.add AINSTANCE 56) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (T0' : rw_cells asegs m4 (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (sj4 : list (bv 64)),
    forall (STATS' : u64arr asegs m4 (Z.add (al_t L) 2800) sj4),
    forall (LSJ' : @eq nat (@length (bv 64) sj4) ASTATS_WORDS),
    forall (HS' : ah_sec (@AH rc DI AQ (@ASEC_of rc) AFK) L st X m4),
    forall (HD' : ah_depot (@AH rc DI AQ (@ASEC_of rc) AFK) L m4),
    forall (HRO' : arelro m4),
    forall (Q1' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 260) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (Q2' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 144) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))),
    forall (Q3' : rw_cells asegs m4 AddrAS.d__ZN14__interception11real_memchrE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memchr)) (@nil cell))),
    forall (RT3' : arep_rt3 m4),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (order : list achunk),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (U64 : u64arr asegs m4 (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m4 (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (i : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order i) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m4 ch (Z.of_nat i) lv))),
    forall (J80 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 80) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))),
    forall (srt : bv 8),
    forall (J128 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 128) (@cons cell (C1 srt) (@nil cell))),
    forall (jstats : list (bv 8)),
    forall (J136 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 136) (@cons cell (CB (Z.to_nat 32) jstats) (@nil cell))),
    forall (jbsl : list (bv 8)),
    forall (J168 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 168) (@cons cell (CB (Z.to_nat 512) jbsl) (@nil cell))),
    forall (J681 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 681) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (jglob : list (bv 8)),
    forall (J704 : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 704) (@cons cell (CB (Z.to_nat 16) jglob) (@nil cell))),
    forall (PZ : aprim0 L m4),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m4),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (GPG' : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (GOT' : rw_cells asegs m4 GOT_CFLAGS (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer21common_flags_dont_useE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d___asan_shadow_memory_dynamic_address)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemBegE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan10kMidMemEndE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan11kHighMemEndE)) (@nil cell)))))))),
    forall (GOT80' : rw_cells asegs m4 (Z.add AddrAS.sec_got_lo 128) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN14__interception11real_memsetE)) (@nil cell))),
    forall (RIC' : rw_cells asegs m4 AddrAS.a___asan_memcpy_1 (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN6__asan21replace_intrin_cachedE)) (@nil cell))),
    forall (LS1' : rw_cells asegs m4 AddrAS.a__ZN6__lsan18EnableInThisThreadEv_1 (@cons cell (C8 (Z_to_bv 64 16)) (@nil cell))),
    forall (REAL' : rw_cells asegs m4 AddrAS.d__ZN14__interception11real_memcpyE (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memcpy)) (@cons cell (C8 (Z_to_bv 64 AddrAS.f_memset)) (@nil cell)))),
    forall (IMAX4' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 3616) (@cons cell (C8 (Z_to_bv 64 (Z.pow 2 40))) (@cons cell (C2 (Z_to_bv 64 16)) (@cons cell (C2 (Z_to_bv 64 2048)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))))),
    forall (FLG5' : rw_cells asegs m4 AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE (@cons cell (C4 (Z_to_bv 64 4294967295)) (@cons cell (C4 (Z_to_bv 64 256)) (@cons cell (C4 (Z_to_bv 64 1024)) (@cons cell (C4 (Z_to_bv 64 16)) (@cons cell (C4 (Z_to_bv 64 2048)) (@nil cell))))))),
    forall (FLG' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 44) (@cons cell (C4 (Z_to_bv 64 4096)) (@cons cell (C4 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 190)) (@nil cell))))),
    forall (HPP' : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE 85) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (SHB' : rw_cells asegs m4 AddrAS.d___asan_shadow_memory_dynamic_address (@cons cell (C8 (Z_to_bv 64 Shadow.KLOW)) (@nil cell))),
    forall (CANP' : rw_cells asegs m4 AddrAS.d__ZN6__asanL17can_poison_memoryE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TI' : rw_cells asegs m4 AddrAS.d__ZN6__asanL14tsd_key_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (TK' : rw_cells asegs m4 AddrAS.d__ZN6__asanL7tsd_keyE (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (INI2' : rw_cells asegs m4 AddrAS.d__ZN6__asanL11asan_initedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell)))),
    forall (LAY' : rw_cells asegs m4 AddrAS.d__ZN6__asan11kHighMemEndE (@cons cell (C8 (Z_to_bv 64 (Z.sub Shadow.KEND 1))) (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell))))),
    forall (MCS' : rw_cells asegs m4 AddrAS.d__ZN6__asanL19malloc_context_sizeE (@cons cell (C4 (Z_to_bv 64 30)) (@nil cell))),
    forall (OOM3' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizerL23allocator_out_of_memoryE (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))))),
    forall (PGC' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizer14PageSizeCachedE (@cons cell (C8 (Z_to_bv 64 4096)) (@nil cell))),
    forall (HK2' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizerL7MFHooksE (@cons cell (C8 (Z_to_bv 64 0)) (@cons cell (C8 (Z_to_bv 64 0)) (@nil cell)))),
    forall (CF8' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 32) (@cons cell (C8 (Z_to_bv 64 128849084416)) (@nil cell))),
    forall (CF34' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 34) (@cons cell (C1 (Z_to_bv 8 1)) (@nil cell))),
    forall (CSMT' : rw_cells asegs m4 (Z.add AddrAS.d__ZN11__sanitizer21common_flags_dont_useE 120) (@cons cell (C8 (Z_to_bv 64 18446744073709551615)) (@nil cell))),
    forall (T88' : rw_cells asegs m4 ATP88 (@cons cell (C8 (Z_to_bv 64 ATSD)) (@nil cell))),
    forall (TSD' : rw_cells asegs m4 ATSD (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (LS2' : rw_cells asegs m4 (Z.add ATP 16) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT8' : rw_cells asegs m4 (Z.add (al_ctx L) 8) (@cons cell (C4 (Z_to_bv 64 0)) (@nil cell))),
    forall (CT' : rw_cells asegs m4 (Z.add (al_ctx L) 152) (@cons cell (C8 (Z_to_bv 64 (al_t L))) (@nil cell))),
    forall (TTctx' : rw_cells asegs m4 (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@nil cell))),
    forall (TT' : rw_cells asegs m4 (Z.add (al_t L) 8) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell)))),
    forall (MTX : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 680) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (jslot : list (bv 8)),
    forall (JSL : forall _ : Z.lt (a_nsec st) (a_nres st), rw_cells asegs m4 (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (@cons cell (CB 8 jslot) (@nil cell))),
    forall (R11' : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE)) (@nil cell)))),
    forall (R12' : rw_cells asegs m4 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE (@cons cell (C8 (Z_to_bv 64 (Z.add AddrAS.a_fmt_fp_3 38632))) (@nil cell))),
    forall (R11h : rw_cells asegs m4 GOT_PGSZ (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer14PageSizeCachedE)) (@nil cell))),
    forall (NAMEP : rw_cells asegs m4 (Z.add GOT_PGSZ 8) (@cons cell (C8 (Z_to_bv 64 AddrAS.d__ZN11__sanitizer22SecondaryAllocatorNameE)) (@nil cell))),
    forall (I64x : rw_cells asegs m4 (Z.add AddrAS.d__ZN6__asanL8instanceE 64) (@cons cell (C8 (Z_to_bv 64 4096)) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@cons cell (C8 (Z_to_bv 64 (al_ptr_array L))) (@nil cell))))),
    forall (LC4 : large_cells (al_ctx L) (al_t L) (al_ptr_array L) m4),
    forall (FROK : forall (a : Z) (_ : @eq bool (@sfresh rc RESV st n a) true), and (@ablk rc a (Z.add a ms)) (and (Z.le (Z.add a ms) (@ATOP rc)) (and (or (Z.le (Z.add a ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) a)) (and (or (Z.le (Z.add a ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 4096) a)) (and (or (Z.le (Z.add a ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) a)) (fill_at m4 (shad a) (Z.div ms 8) 0)))))),
    forall (TS : forall (a nres' : Z) (RNG' : footprint) (m1 m' : forall _ : bv 64, option (bv 8)) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : bv 64) (_ : @eq bool (@sfresh rc RESV st n a) true) (_ : munch (@cons (prod Z Z) (@pair Z Z (Z.sub (@bv_unsigned 64 sp) 2320) (Z.sub (@bv_unsigned 64 sp) 2272)) (@nil (prod Z Z))) m4 m1) (_ : wmono asegs m4 m1) (_ : @large_post rc RNG (Z_to_bv 64 (Z.sub (@bv_unsigned 64 sp) 2320)) a n (al_ctx L) (al_t L) (al_ptr_array L) (a_nres st) (a_nsec st) nres' lo m1 RNG' m') (_ : stk asegs m' lo (Z.sub (@bv_unsigned 64 sp) 2272)), @implF node asegs (at_nodeA asegs) fstepS (exc (prod astate (option BinNums.N))) RNG' (@aembed (@ATOP rc) (prod astate (option BinNums.N)) (@poison0 (prod astate (option BinNums.N)) (Z.add (Z.add a PG) (rz_size n)) (Z.land n (Z.lnot 7)) (@aret (prod astate (option BinNums.N)) (@pair astate (option BinNums.N) (st_sec st nres' a ms n) (@Some BinNums.N (a_next st)))))) (@epostF (prod astate (option aptr)) (fun r RNG' ms' => @amalloc_post rc CI (@AHEAP_P rc (@AH rc DI AQ (@ASEC_of rc) AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m r RNG' ms' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem ms'))) (MS (mkR (Z_to_bv 64 (Z.add AddrAS.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb 672)) (Z_to_bv 64 (Z.add (@bv_unsigned 64 spA) (-128))) gp tp t0' t1' t2' (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 (Z.add a 4096)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 8) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n) (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 (Z.add (@bv_unsigned 64 sp) (-2128))) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 (al_t L)) (Z_to_bv 64 1) t3' t4' t5' t6') F (Z_to_bv 64 (Z.add AddrAS.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb 672)) fc (@None (bv 64)) m' (seg_rom asegs))),
    @implF node asegs (at_nodeA asegs) fstepS (exc (prod astate (option aptr))) RNG (@ebind node Z (prod astate (option aptr)) (@enode node Z (NMmap 0 ms 3 34) (adec_mmap (@ATOP rc) ms 3)) (@KS rc RESV st n)) (@epostF (prod astate (option aptr)) (fun r RNG' ms' => @amalloc_post rc CI (@AHEAP_P rc (@AH rc DI AQ (@ASEC_of rc) AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m r RNG' ms' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem ms'))) (MS (mkR (Z_to_bv 64 (Z.add AddrAS.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb 672)) (Z_to_bv 64 (Z.add (@bv_unsigned 64 spA) (-128))) gp tp t0c t1c t2c (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 (Z.add (al_t L) 208)) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 8) a4c a5c a6c a7c (Z_to_bv 64 8) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n) (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 (Z.add (@bv_unsigned 64 sp) (-2128))) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 (al_t L)) (Z_to_bv 64 1) t3c t4c t5c t6c) F (Z_to_bv 64 AddrAS.f__ZN11__sanitizer17CombinedAllocatorINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEENS_33LargeMmapAllocatorPtrArrayDynamicEE8AllocateEPNS_30SizeClassAllocator64LocalCacheIS6_EEmm) fc (@None (bv 64)) m4 (seg_rom asegs)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st LB n lo tr RESV PRIM ALO RIMG RT4 RCTX RNO RSTO RRI RFK RSFK RDTLS RCLS RPA RSECS RPSH X AR BL HFK MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK N trc ARM TRU LTRC SP47 NB RZ RSE RSR RSM NSE ms MSE MSR MSM WF RT INST T0 T40 CACHES CSTATS sj STATS LSJ UNW TFS TSH CLS HQ HS HD HRO RT2 AVL RT3 SBE PAE SAL SLO SHI PERC OUTC BUSY LIVE FRESH UNIQ CINIT SP1 SP2 SP3 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 OP D_t_p D_c_p kT TBND TBNDa TBNDb jT TIMG TIMGa TIMGb CTXi kC CBND CBNDa CBNDb NODi kN NBND NBNDa NBNDb STOi kR SBND SBNDa SBNDb OPi kP OPs OPsa OPsb OFKi kF OFKs OFKsa OFKsb RHI GPG GOT GOT80 RIC LS1 REAL IMAX4 FLG5 FLG HPP SHB CANP TI TK INI2 LAY MCS OOM3 PGC HK2 CF8 CF34 CSMT T88 TSD LS2 CT8 CT INI1 RSS IMAX3 TTctx TT ARNG0 RCTX4 SPR spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i fr0 junk2 tb m4 HspA MU4 WM4 MI4 ST4 FRa FR16 SS TB LTB TRF FRS UW4 AR4 RT' I32' I48' I64' I72' I112' I680' I984' I40' I56' T0' sj4 STATS' LSJ' HS' HD' HRO' Q1' Q2' Q3' RT3' WFS order PO U64 JK PER J80 srt J128 jstats J136 jbsl J168 J681 jglob J704 PZ SHZ WP WR WL WB WF1 WD GPG' GOT' GOT80' RIC' LS1' REAL' IMAX4' FLG5' FLG' HPP' SHB' CANP' TI' TK' INI2' LAY' MCS' OOM3' PGC' HK2' CF8' CF34' CSMT' T88' TSD' LS2' CT8' CT' TTctx' TT' MTX jslot JSL R11' R12' R11h NAMEP I64x LC4 FROK TS.
    pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSB). fold ms in MSB.
  eapply (calloc_sec_spec RNG (KS RESV st n) (KS2 st n) _ (sfresh RESV st n) _ _ gp tp t0c t1c t2c _ _ _ _ _ _ a4c a5c a6c a7c _ _ _ _ _ _ _ _ _ _ t3c t4c t5c t6c F fc m4 n
            (al_ctx L) (al_t L) (a_ptr_array st) (a_nres st) (a_nsec st) lo sj4 (bv_unsigned srt) jstats jbsl jglob jslot).
  all: rewrite ?PAE.
  all: try lazymatch goal with
       | |- forall x, _ => idtac
       | |- stk _ _ _ _ => rewrite unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
                           replace (bv_unsigned spA + -128) with (bv_unsigned sp - 2272) by (clear -HspA; lia); exact ST4
       | |- mem_inv _ _ => exact MI4
       | |- large_cells _ _ _ _ => exact LC4
       | |- u64arr _ _ _ _ => exact STATS'
       | |- @eq word _ _ => first [exact TP | reflexivity]
       | |- @eq bool _ _ => exact PRIM
       | |- @eq nat _ _ => exact LSJ'
       | |- rw_cells _ _ _ [C1 (Z_to_bv 8 (bv_unsigned _))] => rewrite Z_to_bv8_bv_unsigned; exact J128
       | |- rw_cells _ _ _ [C1 _; C1 _; C1 _; C1 _] => exact MTX
       | |- rw_cells _ _ _ [C8 _; C8 _] => exact I112'
       | |- rw_cells _ _ _ [CB 32 _] => exact J136
       | |- rw_cells _ _ _ [CB 512 _] => exact J168
       | |- rw_cells _ _ _ [CB 16 _] => exact J704
       | |- _ mod 16384 = 0 => exact (proj1 WR)
       | |- iclr _ _ => exact TL4 | |- AIMG_HI <= al_ctx _ => exact CL3    
       | |- sclr (al_ctx _) _ => exact CL1 | |- sclr (al_t _) _ => exact TL1    
       | |- ablk (al_ptr_array _) _ => pose proof (ao_ptr L ALO) as OPx; unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in OPx; unfold ablk, KLS, AIMG_HI; clear -OPx; lia
       | |- ablk _ _ => assumption
       | |- _ \/ _ => first [ub D_t_p; clear -Y; lia | ub D_c_p; clear -Y; lia | unboxed CL5]
       | |- rng _ _ (bv_unsigned _ - _) => rewrite unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
                         eapply rng_sub'; [exact RSTK|]; clear -LO HspA SP47 BOT STK3; unfold AMALLOC_STACK in *; lia
       | |- rng _ _ _ => assumption
       end.
  all: try lazymatch goal with
       | |- forall x, _ => idtac
       | |- _ => rewrite ?unsigned_lit by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia);
              unfold AIMG_HI, AREQMAX, AMALLOC_STACK in *; clear -N LO HspA BOT STK3 SPR TL1 TL2 TL4 CL1 CL2 CL3 OP WB WR TBND TBNDa TBNDb TIMG TIMGa TIMGb CBND CBNDa CBNDb CTXi OPs OPsa OPsb OPi; lia
       end.
  all: match goal with |- forall x, _ => idtac | |- ?G => idtac "REMCS" G end.
  -   exact JSL.
  -   exact FROK.
  -  
    intros a RNG' ms' HF A0 AAL ACE LE.
    destruct (sfresh_false_cases RESV st n a HF) as [B|[E|(B1 & B2 & B3)]].
    + rewrite (KS_unr_bad RESV st n a B). apply implF_ret_unr.
    + exfalso. unfold is_err, TWO64 in E. apply Z.ltb_lt in E. atop_facts. clear -E ACE MSB. lia.
    + rewrite (KS_unr_phantom RESV st n a B1 B2 B3). apply implF_ret_unr.
  -  
    intros a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HF HNE (m1 & MU1 & WM1 & LP) STc.
    rewrite unsigned_lit in MU1, LP, STc by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia).
    replace (bv_unsigned spA + -128 - 48) with (bv_unsigned sp - 2320) in MU1, LP by (clear -HspA; lia).
    replace (bv_unsigned spA + -128) with (bv_unsigned sp - 2272) in MU1, STc by (clear -HspA; lia).
    rewrite ?PAE in LP. rewrite ?PAE in HNE.
    rewrite (KS_fresh_nocommit RESV st n a HF HNE), fin_sec_nocommit. fold ms.
    eapply (TS a (a_nres st) RNG' m1 m'); [exact HF| exact MU1| exact WM1| exact LP| exact STc].
  -  
    intros a HF HE NRB. rewrite <- ?PAE. apply (KS_fresh_commit RESV st n a HF HE NRB).
  -  
    intros a RNG' ms' HF HE OV. rewrite (KS_fresh_overflow RESV st n a HF HE OV). apply implF_ret_unr.
  -  
    intros a r RNG' ms' NE R0 RCE. rewrite <- ?PAE in NE. rewrite (KS2_other st n a r NE R0 ltac:(unfold alloc_ceiling; atop_facts; exact RCE)). apply implF_ret_unr.
  -  
    intros a RNG' m' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' HF HE (m1 & MU1 & WM1 & LP) STc.
    rewrite unsigned_lit in MU1, LP, STc by (clear -SPR HspA LO BOT STK3; unfold AMALLOC_STACK in *; lia).
    replace (bv_unsigned spA + -128 - 48) with (bv_unsigned sp - 2320) in MU1, LP by (clear -HspA; lia).
    replace (bv_unsigned spA + -128) with (bv_unsigned sp - 2272) in MU1, STc by (clear -HspA; lia).
    rewrite ?PAE in LP. rewrite ?PAE in HE.
    pose proof LP as LP0. unfold large_post in LP0. cbv zeta in LP0.
    destruct LP0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & NRB' & _).
    rewrite <- ?PAE. rewrite (KS2_granted st n a) by (rewrite PAE; unfold alloc_ceiling; atop_facts; clear -OP WB NRB' OPs OPsa OPsb OPi; lia).
    rewrite fin_sec_commit. fold ms. unfold K_CHUNKS_BLOCK.
    eapply (TS a (a_nres st + 16384) RNG' m1 m'); [exact HF| exact MU1| exact WM1| exact LP| exact STc].
  Qed.

Theorem amalloc_sec_keep : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (n lo : Z) (tr : list Z) (RESV : list (Z * Z)),
  is_primary n = false ->
   
  AHEAP_P (AH DI AQ ASEC_of AFK) L RNG st LB m ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
  aunw m L RNG lo AMALLOC_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  aresv_ok L RESV ->
  implS asegs RNG (aembed ATOP (amalloc ATOP RESV st n))
        (epostF (fun r RNG' ms' => amalloc_post CI (AHEAP_P (AH DI AQ ASEC_of AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m r RNG' ms' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem ms')))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom asegs)).
Proof.
  intros until RESV. intros PRIM AHP MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK.
  assert (N : 1 <= n <= AREQMAX) by exact NR.
   
  assert (EXARM : exists trc,
      ((bv_unsigned sp + 16 < al_top L /\ uchain m (al_top L) AMALLOC_PC (bv_unsigned sp) (bv_unsigned s0) 28%nat tr /\ (length tr <= 28)%nat /\ trc = bv_unsigned ra :: tr
        /\ rng RNG lo (al_top L - lo))
       \/ (al_top L <= bv_unsigned sp + 16 /\ bv_unsigned sp < 2^47 /\ trc = []))
      /\ In (AMALLOC_PC :: trc) (al_U L) /\ (length trc <= 29)%nat /\ bv_unsigned sp < 2^47).
  { pose proof (alayout_stack L (proj1 AHP)) as (K1 & K2 & K3).
    destruct AUNW as [(T1 & U1 & L1 & I1 & R1)|(T1 & T2 & I1)].
    - exists (bv_unsigned ra :: tr). split; [left; split; [exact T1|]; split; [exact U1|]; split; [exact L1|]; split; [reflexivity| exact R1]|].
      split; [exact I1|]. split; [cbn [length]; clear -L1; lia | clear -T1 K2; lia].
    - exists (@nil Z). split; [right; split; [exact T1|]; split; [exact T2| reflexivity]|]. split; [exact I1|]. split; [cbn [length]; clear; lia | exact T2]. }
  destruct EXARM as (trc & ARM & TRU & LTRC & SP47).
  destruct AHP as (ALO & ARNG & [X [AR BL]] & HFK).
  pose proof (sec_facts n N PRIM) as (NB & RZ & RSE & RSR & RSM & NSE & MSE & MSR & MSM & MSB).
  set (ms := sec_map_size n) in *.
   
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW & TFS & TSH).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ & CINIT).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10).
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  pose proof (ao_ptr L ALO) as OP. unfold aobj in OP. pose proof (ad_t_ptr L ALO) as D_t_p. pose proof (ad_ctx_ptr L ALO) as D_c_p. unfold adisj in D_t_p, D_c_p.
  pose proof (aobj4_int _ (ao_t L ALO)) as (_ & _ & (kT & TBND & TBNDa & TBNDb) & (jT & TIMG & TIMGa & TIMGb)).    
  pose proof (aobj_int _ _ (ao_ctx L ALO) ltac:(clear; lia)) as (CTXi & _ & (kC & CBND & CBNDa & CBNDb)).
  pose proof (aobj_int _ _ (ao_nodes L ALO) ltac:(clear; lia)) as (NODi & _ & (kN & NBND & NBNDa & NBNDb)).
  pose proof (aobj_int _ _ (ao_store L ALO) ltac:(clear; lia)) as (STOi & _ & (kR & SBND & SBNDa & SBNDb)).
  pose proof (aobj_int _ _ (ao_ptr L ALO) ltac:(clear; lia)) as (OPi & _ & (kP & OPs & OPsa & OPsb)).
  pose proof (aobj_int _ _ (ao_fake L ALO) ltac:(clear; lia)) as (OFKi & _ & (kF & OFKs & OFKsa & OFKsb)).
  pose proof (ao_res_hi L ALO) as RHI.
  pose proof RT as RT0.
  destruct RT0 as (GPG & GOT & GOT80 & RIC & LS1 & REAL & IMAX4 & FLG5 & FLG & HPP & SHB & CANP & TI & TK & INI2 & LAY & MCS & OOM3
                    & PGC & HK2 & CF8 & CF34 & CSMT & T88 & TSD & LS2 & CT8 & CT).
  pose proof INI2 as INI. rw_split INI 1%nat INI1 INIx. clear INIx.
  pose proof OOM3 as OOM. rw_split OOM 2%nat OOMx RSS. clear OOMx.
  pose proof IMAX4 as IMAX. rw_split IMAX 3%nat IMAX3 IMAXx. clear IMAXx.
  pose proof T0 as TT0. rw_split TT0 1%nat TTctx TT.
  pose proof ARNG as ARNG0. destruct ARNG as (RIMG & RT4 & RCTX & RNO & RSTO & RRI & RFK & RSFK & RDTLS & RCLS & RPA & RSECS & RPSH).
  assert (RCTX4 : rng RNG (al_ctx L) 4096) by (eapply rng_sub'; [exact RCTX|]; clear; lia).
  word_range sp SPR.
  box CL5. box DL7. box DL8. box DL9. box DL10. box D_t_p. box D_c_p.
   
  rewrite (amalloc_sec_eq RESV st n N PRIM). fold ms.
   
  iprefix. eapply evtF_cut.
  { eapply (malloc_pre_spec_sec L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m n (al_t L) lo (al_top L) (al_bot L) tr trc).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => exact ST
         | |- mem_inv _ _ => exact MI
         | |- allocA_cells _ _ _ => unfold allocA_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- (_ /\ _) \/ (_ /\ _) => exact ARM
         | |- _ \/ _ => unboxed CL5
         | |- @eq word _ _ => first [exact TP | exact Ha0]
         | |- is_primary _ = _ => exact PRIM
         end.
    all: try lazymatch goal with
         | |- rw_cells _ _ _ _ => assumption
         | |- rng _ _ _ => assumption
         end.
    all: try assumption.
    all: try (generalize N NR LO BOT SP47 STK1 STK2 STK3 SP1 SP2 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 LTRC RA4 SP16;
              clear; intros; unfold AIMG_HI, AMALLOC_STACK, AREQMAX, UDEPTH in *; lia).
    all: match goal with |- ?G => idtac "REMPRE" G end. }
  cbv beta. intros ms4 P4. unfold malloc_pre_postS in P4.
  destruct P4 as (spA & t0c & t1c & t2c & a4c & a5c & a6c & a7c & t3c & t4c & t5c & t6c & s0A & s1A & s2A & s3A & s4A & s5A & s0i & fr0 & junk2 & tb & m4
                  & -> & HspA & MU4 & WM4 & MI4 & ST4 & FRa & FR16 & SS & TB & LTB & TRF & FRS & UW4).
  apply evtF_done.
  assert (AR4 : AREP (AH DI AQ ASEC_of AFK) L st X m4).
  { eapply (AREP_frame_pre _ HL L st X m m4); [exact ALO | exact AR | exact MU4 | exact WM4 | | exact UW4].
    apply Forall_cons; [unfold apre; cbn [fst snd]; intros _; left; unfold AMALLOC_STACK in *; clear -LO BOT STK3; lia|].
    apply Forall_cons; [unfold apre; cbn [fst snd]; intros _; right; split; reflexivity| apply Forall_nil]. }
   
  pose proof AR4 as AR0. destruct AR0 as (_ & RT' & INST' & THR' & _ & _ & HS' & HD' & HRO' & RT2' & _ & RT3').
  destruct THR' as (T0' & _ & _ & _ & [sj4 [STATS' LSJ']] & _).
  destruct INST' as (I32' & I48' & I64' & I72' & I112' & I680' & I984' & I40' & I56').
  pose proof HS' as HS0. unfold AH in HS0. cbn [ah_sec] in HS0. unfold ASEC_of in HS0.
  destruct HS0 as (WFS & ARR & INST2 & PZ & SHZ). pose proof WFS as (_ & WP & WR & WL & WB & WF1 & WD).
  destruct INST2 as (J80 & [srt J128] & J136 & J168 & J681 & J704).
  destruct ARR as (order & PO & U64 & JK & PER).
  pose proof RT' as RT0.
  destruct RT0 as (GPG' & GOT' & GOT80' & RIC' & LS1' & REAL' & IMAX4' & FLG5' & FLG' & HPP' & SHB' & CANP' & TI' & TK' & INI2' & LAY' & MCS' & OOM3'
                    & PGC' & HK2' & CF8' & CF34' & CSMT' & T88' & TSD' & LS2' & CT8' & CT').
  pose proof T0' as TT0'. rw_split TT0' 1%nat TTctx' TT'.
   
  destruct J136 as [jstats J136]. destruct J168 as [jbsl J168]. destruct J704 as [jglob J704].
  cbn [Z.to_nat Pos.to_nat Pos.iter_op Nat.add Nat.mul] in J136, J168, J704.
   
  assert (MTX : rw_cells asegs m4 (AddrAS.d__ZN6__asanL8instanceE + 0x2a8) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]).
  { apply (proj2 (rw_cells_app asegs m4 (AddrAS.d__ZN6__asanL8instanceE + 0x2a8) [C1 (Z_to_bv 8 0)] [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)])). split; [exact I680'| exact J681]. }
   
  assert (JSL : exists jslot, a_nsec st < a_nres st -> rw_cells asegs m4 (al_ptr_array L + 8 * a_nsec st) [CB 8 jslot]).
  { destruct (Z_lt_le_dec (a_nsec st) (a_nres st)) as [LT|GE].
    - destruct (junk_split m4 (al_ptr_array L + 8 * a_nsec st) 8 (8 * (a_nres st - a_nsec st) - 8)
                 ltac:(replace (8 + (8 * (a_nres st - a_nsec st) - 8)) with (8 * (a_nres st - a_nsec st)) by (clear; lia); exact JK)
                 ltac:(clear; lia) ltac:(clear -LT; lia)) as [[js J8] _].
      exists js. intros _. exact J8.
    - exists (repeat (Z_to_bv 8 0) 8). intros LT. exfalso. clear -LT GE. lia. }
  destruct JSL as [jslot JSL].
   
  destruct RT2' as (Q1' & Q2' & Q3').
  pose proof RT3' as RT30. destruct RT30 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R11' & R12' & _).
  pose proof R11' as R11a. rw_split R11a 1%nat R11h NAMEP. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ Z.add Pos.add] in NAMEP.
  assert (I64x : rw_cells asegs m4 (AddrAS.d__ZN6__asanL8instanceE + 0x40) [C8 (Z_to_bv 64 4096); C8 (Z_to_bv 64 (al_ptr_array L)); C8 (Z_to_bv 64 (al_ptr_array L))]).
  { apply (proj2 (rw_cells_app asegs m4 (AddrAS.d__ZN6__asanL8instanceE + 0x40) [C8 (Z_to_bv 64 4096)] [C8 (Z_to_bv 64 (al_ptr_array L)); C8 (Z_to_bv 64 (al_ptr_array L))])).
    split; [exact I64'|]. apply (proj2 (rw_cells_app asegs m4 _ [C8 (Z_to_bv 64 (al_ptr_array L))] [C8 (Z_to_bv 64 (al_ptr_array L))])).
    split; [exact I72'| exact J80]. }
  assert (LC4 : large_cells (al_ctx L) (al_t L) (al_ptr_array L) m4).
  { unfold large_cells. split; [unfold rmap_cells; split; [exact GPG'| split; [exact PGC'| split; [exact GOT'| split; [exact Q1'| exact Q2']]]]|].
    split; [eapply poison_cells_of_rt'; exact RT'|]. split; [exact NAMEP|]. split; [exact R12'|].
    split; [exact TI'|]. split; [exact TK'|]. split; [exact T88'|]. split; [exact TSD'|]. split; [exact CT'| exact I64x]. }
   
  assert (FROK : forall a, sfresh RESV st n a = true ->
        ablk a (a + ms) /\ a + ms <= ATOP
     /\ (a + ms <= al_t L \/ al_t L + 4096 <= a) /\ (a + ms <= al_ctx L \/ al_ctx L + 4096 <= a) /\ (a + ms <= al_ptr_array L \/ al_ptr_array L + 8388608 <= a)
     /\ fill_at m4 (shad a) (ms / 8) 0).
  { intros a HF.
    pose proof (valid_geo L RESV st n a N PRIM HF ROK) as (AAL & AHI0 & ACE & MSP & _). fold ms in ACE, MSP.
    destruct (ablk_int _ _ AHI0) as (kA & ABND & ABNDa & ABNDb & ABNDc & ABNDd). pose proof (sec_facts n N PRIM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & MSBx). fold ms in MSBx.    
    destruct (ablk_shad_int _ _ AHI0 ltac:(clear -AAL; Z.div_mod_to_equations; lia) ltac:(clear -MSBx; lia)) as (kS & ASD & ASDa & ASDb & SA1 & SA3).    
    pose proof (valid_clear L RESV st n a N PRIM HF ROK) as (C_t & C_c & C_r & C_p & _). fold ms in C_t, C_c, C_p.
    unfold K_HIGH_MEM in AHI0. split; [exact AHI0|]. split; [exact ACE|]. split; [exact C_t|]. split; [clear -C_c; lia|]. split; [exact C_p|].
    unfold fill_at. apply (azero_cb m4 (shad a) (ms / 8) (ms / 8)); [| clear -MSB; Z.div_mod_to_equations; lia].
    eapply (ashz_azero L _ m4 a ms SHZ); [clear -AAL; Z.div_mod_to_equations; lia| exact AHI0| exact ACE| clear -MSB; lia
      | exact (valid_hulls L RESV st n a N PRIM HF ROK)| exact (valid_chunks L RESV st n a N PRIM HF ROK)]. }
   
  assert (TS : forall (a nres' : Z) RNG' (m1 m' : amem) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    sfresh RESV st n a = true ->
    munch [(bv_unsigned sp - 2320, bv_unsigned sp - 2272)]%Z m4 m1 -> wmono asegs m4 m1 ->
    large_post RNG (Z_to_bv 64 (bv_unsigned sp - 2320)) a n (al_ctx L) (al_t L) (al_ptr_array L) (a_nres st) (a_nsec st) nres' lo m1 RNG' m' ->
    stk asegs m' lo (bv_unsigned sp - 2272) ->
    implS asegs RNG' (aembed ATOP (poison0 (a + PG + rz_size n) (Z.land n (Z.lnot 7)) (aret (st_sec st nres' a ms n, Some (a_next st)))))
          (epostF (fun r RNG' ms' => amalloc_post CI (AHEAP_P (AH DI AQ ASEC_of AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m r RNG' ms' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ImgShKeepSA.imgsh_keepSA m (ms_mem ms')))
          (MS (mkR (Z_to_bv 64 (AddrAS.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x2a0)) (Z_to_bv 64 (bv_unsigned spA + -128)) gp tp t0' t1' t2'
                   (Z_to_bv 64 0) (Z_to_bv 64 n) (Z_to_bv 64 (a + 4096)) a1' a2' a3' a4' a5' a6' a7'
                   (Z_to_bv 64 8) (Z_to_bv 64 (needed_size n)) (Z_to_bv 64 (rz_size n)) (Z_to_bv 64 n)
                   (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (-8)) (Z_to_bv 64 7) (Z_to_bv 64 (al_t L)) (Z_to_bv 64 1)
                   t3' t4' t5' t6')
              F (Z_to_bv 64 (AddrAS.f__ZN6__asan9Allocator8AllocateEmmPN11__sanitizer18BufferedStackTraceENS_9AllocTypeEb + 0x2a0)) fc None m' (seg_rom asegs))).
  {
    exact (amalloc_sec_fresh L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st LB n lo tr RESV PRIM ALO RIMG RT4 RCTX RNO RSTO RRI RFK RSFK RDTLS RCLS RPA RSECS RPSH X AR BL HFK MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK N trc ARM TRU LTRC SP47 NB RZ RSE RSR RSM NSE MSE MSR MSM WF RT INST T0 T40 CACHES CSTATS sj STATS LSJ UNW TFS TSH CLS HQ HS HD HRO RT2 AVL RT3 SBE PAE SAL SLO SHI PERC OUTC BUSY LIVE FRESH UNIQ CINIT SP1 SP2 SP3 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 OP D_t_p D_c_p kT TBND TBNDa TBNDb jT TIMG TIMGa TIMGb CTXi kC CBND CBNDa CBNDb NODi kN NBND NBNDa NBNDb STOi kR SBND SBNDa SBNDb OPi kP OPs OPsa OPsb OFKi kF OFKs OFKsa OFKsb RHI GPG GOT GOT80 RIC LS1 REAL IMAX4 FLG5 FLG HPP SHB CANP TI TK INI2 LAY MCS OOM3 PGC HK2 CF8 CF34 CSMT T88 TSD LS2 CT8 CT INI1 RSS IMAX3 TTctx TT ARNG0 RCTX4 SPR spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i fr0 junk2 tb m4 HspA MU4 WM4 MI4 ST4 FRa FR16 SS TB LTB TRF FRS UW4 AR4 RT' I32' I48' I64' I72' I112' I680' I984' I40' I56' T0' sj4 STATS' LSJ' HS' HD' HRO' Q1' Q2' Q3' RT3' WFS order PO U64 JK PER J80 srt J128 jstats J136 jbsl J168 J681 jglob J704 PZ SHZ WP WR WL WB WF1 WD GPG' GOT' GOT80' RIC' LS1' REAL' IMAX4' FLG5' FLG' HPP' SHB' CANP' TI' TK' INI2' LAY' MCS' OOM3' PGC' HK2' CF8' CF34' CSMT' T88' TSD' LS2' CT8' CT' TTctx' TT' MTX jslot JSL R11' R12' R11h NAMEP I64x LC4 FROK).
  }
   
  exact (amalloc_sec_calloc L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st LB n lo tr RESV PRIM ALO RIMG RT4 RCTX RNO RSTO RRI RFK RSFK RDTLS RCLS RPA RSECS RPSH X AR BL HFK MI ST BOT LO TP Ha0 NR AUNW S0NE RA4 RANE SP16 RSTK ROK N trc ARM TRU LTRC SP47 NB RZ RSE RSR RSM NSE MSE MSR MSM WF RT INST T0 T40 CACHES CSTATS sj STATS LSJ UNW TFS TSH CLS HQ HS HD HRO RT2 AVL RT3 SBE PAE SAL SLO SHI PERC OUTC BUSY LIVE FRESH UNIQ CINIT SP1 SP2 SP3 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 OP D_t_p D_c_p kT TBND TBNDa TBNDb jT TIMG TIMGa TIMGb CTXi kC CBND CBNDa CBNDb NODi kN NBND NBNDa NBNDb STOi kR SBND SBNDa SBNDb OPi kP OPs OPsa OPsb OFKi kF OFKs OFKsa OFKsb RHI GPG GOT GOT80 RIC LS1 REAL IMAX4 FLG5 FLG HPP SHB CANP TI TK INI2 LAY MCS OOM3 PGC HK2 CF8 CF34 CSMT T88 TSD LS2 CT8 CT INI1 RSS IMAX3 TTctx TT ARNG0 RCTX4 SPR spA t0c t1c t2c a4c a5c a6c a7c t3c t4c t5c t6c s0A s1A s2A s3A s4A s5A s0i fr0 junk2 tb m4 HspA MU4 WM4 MI4 ST4 FRa FR16 SS TB LTB TRF FRS UW4 AR4 RT' I32' I48' I64' I72' I112' I680' I984' I40' I56' T0' sj4 STATS' LSJ' HS' HD' HRO' Q1' Q2' Q3' RT3' WFS order PO U64 JK PER J80 srt J128 jstats J136 jbsl J168 J681 jglob J704 PZ SHZ WP WR WL WB WF1 WD GPG' GOT' GOT80' RIC' LS1' REAL' IMAX4' FLG5' FLG' HPP' SHB' CANP' TI' TK' INI2' LAY' MCS' OOM3' PGC' HK2' CF8' CF34' CSMT' T88' TSD' LS2' CT8' CT' TTctx' TT' MTX jslot JSL R11' R12' R11h NAMEP I64x LC4 FROK TS).
Qed.
Theorem amalloc_sec : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (n lo : Z) (tr : list Z) (RESV : list (Z * Z)),
  is_primary n = false ->
   
  AHEAP_P (AH DI AQ ASEC_of AFK) L RNG st LB m ->
  mem_inv asegs m ->
  stk asegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
  aunw m L RNG lo AMALLOC_PC sp s0 ra tr ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (bv_unsigned sp - lo) ->
  aresv_ok L RESV ->
  implS asegs RNG (aembed ATOP (amalloc ATOP RESV st n))
        (epostF (amalloc_post CI (AHEAP_P (AH DI AQ ASEC_of AFK)) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom asegs)).
Proof.
  intros. eapply implF_mono; [eapply amalloc_sec_keep; eassumption |].
  intros [|rk] RNGk msk HK; [exact I | exact (proj1 HK)].
Qed.
End S.
End CANSEC1.
