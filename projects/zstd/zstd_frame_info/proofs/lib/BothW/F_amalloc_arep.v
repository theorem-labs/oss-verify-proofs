(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.LibA Require Import ExecF ITreeA StepF.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib Require Import BothW.BImg BothW.AProto BothW.ABase BothW.ABytes BothW.AMalloc_iface BothW.ADepot_iface BothW.ARep BothW.ALayout BothW.AHeapP BothW.ARepKit
     BothW.AKit BothW.AKit2 AsanW.AModelFacts BothW.F_apoison BothW.F_aalloc1 BothW.F_aalloc2 BothW.F_aalloc BothW.F_amalloc_icpt.
From OSSVerify.Proofs.zstd.zstd_frame_info.lib.Common Require Import RunDraw.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Section S.
(* [comment removed for export] *)
Variable DI : ADepotIface.
Variables (AQ ASEC : alayout -> astate -> aconc -> amem -> Prop) (AFK : alayout -> list ablock -> amem -> Prop).
Definition AH : aholes := mkAHoles AQ ASEC (ADEPOT DI) AFK.
Hypothesis HL : ahole_laws AH.
(* [comment removed for export] *)
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => 0x10000 <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI) CI.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Definition store_fast_stmt : Prop :=
  forall (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
         (m : amem) (st : astate) (LB : list ablock) (X : aconc) (n lo c cnt k b1 : Z) (maxc csz : word),
  let S := size_of_class c in let AB := aslot_addr L c k in let UB := AB + rz_size n in let PG := shad UB + shlen (n - n mod 8) in
  alayout_ok L -> arng L RNG st -> AREP AH L st X m -> ablocks L st X LB -> AFK L LB m ->
  1 <= n <= 448 -> class_id (needed_size n) = c -> c_count (get_cls st c) = cnt -> 0 < cnt ->
  nth_error (xc_cache (x_cls X c)) (Z.to_nat (cnt - 1)) = Some k -> busy_of X c k = None -> 0 <= k < ndist st c ->
  maxc = Z_to_bv 64 (max_count st c) -> csz = Z_to_bv 64 S -> 0 <= b1 < 256 ->
  ATOP <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  (* [comment removed for export] *)
  (16 < rz_size n -> junk_at m (AB + 16) (rz_size n - 32)) ->
  junk_at m (UB + n) (S - rz_size n - n) ->
  fill_at m (shad AB + 1) (shlen (rz_size n) - 1) 0xfa ->
  fill_at m (PG + (if n mod 8 =? 0 then 0 else 1)) (shlen S - shlen (rz_size n) - shlen (n - n mod 8) - (if n mod 8 =? 0 then 0 else 1)) 0xfa ->
  junk_at m (al_t L + 2768) 16 -> junk_at m (al_t L + 2792) 8 ->
  forall ms',
    malloc_fast_post DI L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n (al_t L) c cnt AB UB PG (if n mod 8 =? 0 then 0 else 1) lo b1 maxc csz m ms' ->
    amalloc_post CI (AHEAP_P AH) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m
      (set_next (N.succ (a_next st)) (set_live (<[ a_next st := CPrim c n ]> (a_live st))
         (put_cls c (cls_set_count (cnt - 1) (get_cls st c)) st)), Some (a_next st)) RNG ms'.
Hypothesis STORE : store_fast_stmt.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
#[using="STORE"] Theorem amalloc_fast : forall (L : alayout) (RNG : footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (n lo : Z) (tr : list Z) (RESV : list (Z * Z)),
  (* [comment removed for export] *)
  1 <= n <= 448 -> 0 < c_count (get_cls st (class_id (needed_size n))) ->
  (* [comment removed for export] *)
  AHEAP_P AH L RNG st LB m ->
  mem_inv bsegs m ->
  stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
  bv_unsigned sp + 16 < al_top L ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 n -> 0 <= n <= AREQMAX ->
  uchain m (al_top L) AMALLOC_PC (bv_unsigned sp) (bv_unsigned s0) UDEPTH tr ->
  In (AMALLOC_PC :: bv_unsigned ra :: tr) (al_U L) ->
  bv_unsigned s0 <> bv_unsigned sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC -> (length tr <= 28)%nat ->
  bv_unsigned sp mod 16 = 0 ->
  rng RNG lo (al_top L - lo) ->
  implS bsegs RNG (aembed ATOP (amalloc ATOP RESV st n))
        (epostF (amalloc_post CI (AHEAP_P AH) L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).
Proof.
  intros until RESV. intros N POS AH MI ST BOT LO TOP TP Ha0 NR UC TRU S0NE RA4 RANE LTR SP16 RSTK.
  destruct AH as (ALO & ARNG & [X [AR BL]] & HFK).
  remember (class_id (needed_size n)) as c eqn:HC0. symmetry in HC0.
  pose proof (small_facts n N) as (PRIM & NS & RZR & RZE & RSR & RSM & NSR).
  pose proof (class_small_facts n c N HC0) as (C16 & HC & SZC & NSZ).
  remember (c_count (get_cls st c)) as cnt eqn:HCNT. symmetry in HCNT.
  Local Ltac2 Set LiaHints.tbl := fun () => "0140?1047820382.74  11357587238.8  11753044101.1  16701876745.15 1703943217.175 17794445592.74 17986879152.18 17986879152.74 18930958230.28519033156465.74 21896864159.25523070807694.18323225275505.1752431248216.183 2752957518.18  29782367974.19929782367974.20529782367974.20729782367974.20829782367974.29330940542853.14 32157486867.11 33767850407.2  35383541791.9  35592600517.74 35700282015.1  36324915192.2  36476002851.13236476002851.27736476002851.91 37095059129.21 3844512522.4   39774293880.3  40636497613.7  4238466200.283 42520474738.21 45136389642.4  45351322477.17645445784842.4  46935884442.12 46987805029.1  47229248841.17548612460294.12 5005358905.5   50403105026.28351305796017.4  51796692231.17251828772229.6  52041393011.74 5410168840.74  54969794426.74 55097751038.15 56023370143.25556584786641.2  57325756723.13 57908605128.28258598137285.17358598137285.1745862544853.176 62872781401.13 63374621462.25365504523926.2516650458915.281 6718031719.74  68148159701.13 8626070058.172 8626070058.174 8626070058.175 00000500H00I00d01901A01F01K01\01i02:03503g04:04W04h05905J05[05l06E06W06\06k07407507807I07^07g08G08K08P08d09709X09\09i09m0:@0:A0:h0;?0;G0;Z0;[0;k0<40<A0<L0<T0<k0=<0==0=J0=[0=k0>;0>n0?50?F0?W0?l0@80@O0@o0AO0B9S3CL2S3KS03KS12A12A23C16SS4SHM14SHM23GR33GR43GR53GR7S3LTR3LCH3LSJ3KS03KS1S3SP12G1S3BOTS3BOTS3LTR3LCH3LSJ3KS0S2LO3BOT4STK3S3LTR3LCH3LSJ3KS0S3LTR2NS3RSR3NSR2HC3SZC3NSZ3LCH3LSJ3SLO2A13SP13KS02G12G42G5S3LTR2NS3RZE3RSR3NSR2HC3SZC3NSZ3LCH3LSJ3SLO2A13KS0S1N3LTR3LCH3LSJ3KS0S2G42G52A13RZR3EUB3NSZ2NS3RSRS3LTR3LCH3LSJ3KS0S3LTR3LCH3LSJ3KS0S3LTR3LCH3LSJ3KS0S3LTR3LCH3LSJ3KS0S3LTR3LCH3LSJ3KS0S2G42G52A13RZR3NSZ2NS3RSRS2G42A12A23C163SZCS3RZRS2G12G23SP13SP2S3GR33GR7SS1NS3LTR3C163LCH3LSJS3LTR3C163LCH3LSJ3KS0S3LTR3C16S2G42G52A13NSZ3RSR2NS2G34REG82n0S2G3S3DJCS3POS4HCNT4CNTB4MC16S3LTR3LCH3LSJ3KS01BS2G42G52A11N3NSZ3RSR2NS2G34REG81eS2G3S3LTR3LCH3LSJS2G3S3NSZ2NS3RSR3SZC2M0SS3LTR3SZC3NSZ3LCH3LSJ3SLO2A12A23KS03KS1S3NSZ2NS3RSR3RSM3SZC2M0S3SP32A4S3LTR3LCH3LSJ3KS01BSS3LTR2KR3LCH3LSJS3SP33KS2S3SZC3NSZ3HC0S4ACK14ACK2S4STK31HS4SHM14SHM23GR33GR53GR7S3LTR3LCH3LSJ3KS0SS3GR63GR93GR5S3LTR3LCH3LSJ3KS0S3LTR2KR3LCH3LSJS3LTR2KR3LCH3LSJS3LTR2NS3RZE3RSR3NSR2HC3NSZ3LCH3LSJ3SLO2A12P02M12M2S3GR21NS3LTR3LCH3LSJ3KS0S3LTR3LCH3LSJ3KS0S3LTR3C163LCH3LSJ3KS0S3SP22G23EUBS4SHM14SHM23GR33GR43GR7S3LTR3RSR3NSR3NSZ3LCH3LSJ3SLO2A1S3LTR3RSR3NSR3NSZ3LCH3LSJ3SLO2A1S3LTR2NS3RZE3RSR3NSR2HC3NSZ3LCH3LSJ3SLO2A1".
destruct (kit_cache_pop AH L st X m c cnt AR ltac:(unfold K_NUM_CLASSES; lia) HCNT POS)
    as (k & chunks & NK & NB & KR & CR & CH & LCH & NTH & JK & FSH).
  (* [comment removed for export] *)
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & RT2 & AVL & RT3).
  destruct THR as (T0 & T40 & CACHES & CSTATS & [sj [STATS LSJ]] & UNW).
  pose proof WF as WF0. destruct WF0 as (SBE & PAE & SAL & SLO & SHI & PERC & OUTC & BUSY & LIVE & FRESH & UNIQ).
  destruct (PERC c ltac:(unfold K_NUM_CLASSES; lia)) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & LENF & LENC & CNTB & ND & RANGE).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10).
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  (* [comment removed for export] *)
  set (S := size_of_class c) in *.
  set (AB := aslot_addr L c k) in *.
  assert (KSF : 0 <= k * S /\ k * S + S <= c_allocated_user (get_cls st c) /\ (k * S) mod 16 = 0).
  { unfold ndist in KR. fold S in KR. rewrite SZC in *.
    assert (P0 : 0 <= k * (32 * c)) by (apply Z.mul_nonneg_nonneg; lia).
    assert (Q1 : k + 1 <= c_allocated_user (get_cls st c) / (32 * c)) by lia.
    assert (M1 : (k + 1) * (32 * c) <= c_allocated_user (get_cls st c) / (32 * c) * (32 * c)) by (apply Z.mul_le_mono_nonneg_r; lia).
    pose proof (Z.mul_div_le (c_allocated_user (get_cls st c)) (32 * c) ltac:(lia)) as M2.
    split; [exact P0|]. split.
    - rewrite Z.mul_add_distr_r, Z.mul_1_l in M1. rewrite (Z.mul_comm (32 * c)) in M2. lia.
    - replace (k * (32 * c)) with ((k * 2 * c) * 16) by lia. apply Z_mod_mult. }
  destruct KSF as (KS0 & KS1 & KS2).
  assert (GEO : al_space_beg L <= AB /\ AB + S <= al_space_beg L + K_SPACE_SIZE /\ AB mod 16 = 0
                /\ AB + S <= aregion L c + c_allocated_user (get_cls st c) /\ aregion L c <= AB).
  { subst AB. unfold aslot_addr, aregion, K_REGION, K_SPACE_SIZE, K_FREEARR_OFF, K_ALIGN in *. fold S.
    remember (k * S) as KS eqn:HKS. clear HKS.
    change (2^37) with 137438953472. change (2^32) with 4294967296 in *.
    split; [lia|]. split; [lia|]. split; [| lia].
    clear -SP3 C16 KS2. (OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia). }
  destruct GEO as (G1 & G2 & G3 & G4 & G5).
  assert (EAB : AB = aslot_addr L c k) by reflexivity. clearbody AB.
  assert (ES : S = size_of_class c) by reflexivity.
idtac "MK0".
  box CL5. box DL7. box DL8. box DL9. box DL10.
  (* [comment removed for export] *)
  pose proof (rz_size_small_cases n N) as RZC.
  destruct (slot_carve m AB S n (rz_size n) JK RZC ltac:(lia) ltac:(fold S in NSZ; lia))
    as (b0 & b1 & szh & szl & ctxj & uj & j1 & j2 & HDR & B1 & UJ & LH & TL).
idtac "MK1".
  set (UB := AB + rz_size n) in *. assert (EUB : UB = AB + rz_size n) by reflexivity. clearbody UB.
  idtac "MK2".
  (* [comment removed for export] *)
  set (grz := shlen (rz_size n)). set (g := shlen (n - n mod 8)). set (room := if n mod 8 =? 0 then 0 else 1).
  assert (GR12 : grz = rz_size n / 8 /\ g = (n - n mod 8) / 8).
  { subst grz g. unfold shlen. rewrite !Z.shiftr_div_pow2 by lia. split; reflexivity. }
  destruct GR12 as [GR1 GR2].
idtac "MK3".
  assert (GR3 : 2 <= grz) by (rewrite GR1; generalize RZR; clear; intros; OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia).
  assert (GR4 : 0 <= g) by (rewrite GR2; generalize N; clear; intros; OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia).
  assert (GR5 : 0 <= room <= 1) by (subst room; clear; destruct (n mod 8 =? 0); lia).
idtac "MK4".
  assert (GR6 : grz + g + room <= shlen S).
  { rewrite GR1, GR2. subst room. unfold shlen. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    fold S in NSZ. generalize NSZ NS RSR RSM SZC C16 N RZC. clear. intros.
    destruct RZC as [E|[E|E]]; rewrite E in *;
      destruct (Z.eqb_spec (n mod 8) 0) as [M0|M0]; OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia. }
idtac "MK5".
  assert (GR7 : shad UB = shad AB + grz).
  { rewrite GR1, EUB. unfold shad, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    generalize G3 RZC. clear. intros. destruct RZC as [E|[E|E]]; rewrite E; OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia. }
idtac "MK6".
  assert (GR89 : 0x2008fff7000 <= shad AB /\ shad AB + shlen S <= 0x10007fef8000).
  { unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    unfold K_SPACE_SIZE, K_SPACE_EXTRA in *. generalize G1 G2 SP1 SP2. clear. intros. OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia. }
  destruct GR89 as [GR8 GR9].
idtac "MK7".
  destruct (shadow_carve m (shad AB) (shlen S) grz g room FSH GR3 GR4 GR6 GR5) as (SHA & SHpre & [sjunk SHU] & SHP & SHsuf).
  rewrite <- GR7 in SHU, SHP, SHsuf.
  set (PG := shad UB + g) in *.
idtac "MK8".
  (* [comment removed for export] *)
  pose proof RT as RT0.
  destruct RT0 as (GPG & GOT & GOT80 & RIC & LS1 & REAL & IMAX4 & FLG5 & FLG & HPP & SHB & CANP & TI & TK & INI2 & LAY & MCS & OOM3
                    & PGC & HK2 & CF8 & CF34 & CSMT & T88 & TSD & LS2 & CT8 & CT).
  pose proof INI2 as INI. rw_split INI 1%nat INI1 INIx. clear INIx.
  pose proof OOM3 as OOM. rw_split OOM 2%nat OOMx RSS. clear OOMx.
  pose proof IMAX4 as IMAX. rw_split IMAX 3%nat IMAX3 IMAXx. clear IMAXx.
  pose proof HK2 as HK. rw_split HK 1%nat HK1 HKx. clear HKx.
  pose proof T0 as TT0. rw_split TT0 1%nat TTctx TT.
  destruct (junk_split m (al_t L + 2768) 16 16 CSTATS ltac:(lia) ltac:(lia)) as [CSa CSb].
  destruct (junk_split m (al_t L + 2768 + 16) 8 8 CSb ltac:(lia) ltac:(lia)) as [CS8 CSc].
  replace (al_t L + 2768 + 16) with (al_t L + 2784) in CS8 by lia.
  replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) in CSc by lia.
  destruct (c8_of_junk m _ CS8) as [stj STS].
  destruct INST as (I32 & I48 & I64 & I72 & I112 & I680 & I984 & I40 & I56).
  destruct ARNG as (RIMG & RT4 & RCTX & RNO & RST & RRI & RFK & RSFK & RDTLS & RCLS & RPA & RSECS & RPSH).
  destruct (RCLS c ltac:(unfold K_NUM_CLASSES; lia)) as (RREG & RSREG & RFA & RSFA).
  pose proof (max_cached_le16 c ltac:(lia)) as MC16.
idtac "MK9".
  (* [comment removed for export] *)
  assert (ACK : bv_unsigned (Z_to_bv 64 (acompact c k)) = k * 2 * c /\ k * 2 * c < 2^32).
  { unfold acompact. fold S. rewrite SZC. replace (32 * c / 16) with (2 * c) by (generalize C16; clear; intros; OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia).
    replace (k * (2 * c)) with (k * 2 * c) by lia.
    assert (B : 0 <= k * 2 * c < 2^32).
    { unfold K_FREEARR_OFF in A2. rewrite SZC in KS1, KS0. generalize KS0 KS1 A1 A2 C16; clear; intros. lia. }
    rewrite unsigned_lit by lia. lia. }
  destruct ACK as [ACK1 ACK2].
  assert (HABf : AB = al_space_beg L + c * 2 ^ 32 + 16 * bv_unsigned (Z_to_bv 64 (acompact c k))).
  { rewrite ACK1, EAB. unfold aslot_addr, aregion, K_REGION. fold S. rewrite SZC. generalize C16; clear; intros; lia. }
  destruct (alayout_slot_disj L AB 65536 ALO G1 ltac:(unfold K_SPACE_SIZE, K_FREEARR_OFF, aregion, K_REGION in *; generalize G4 A1 A2 C16 SP1 SZC; clear; intros; change (2^37) with 137438953472; lia) ltac:(lia))
    as (DJT & DJC & DJN & DJS & DJF).
  assert (RUf : rng RNG (UB - 16) (n + 16)) by (eapply rng_sub'; [exact RREG|]; generalize G4 G5 A1 RZR N EUB KS0 NSZ NS RSR; clear; intros; lia).
  assert (RABf : rng RNG AB 16) by (eapply rng_sub'; [exact RREG|]; generalize G4 G5 A1 RZR N NSZ NS RSR; clear; intros; lia).
  assert (REG8 : aregion L c mod 8 = 0 /\ c_mapped_user (get_cls st c) mod 8 = 0).
  { unfold aregion, K_REGION, K_USER_MAP, K_ALIGN in *. generalize SP3 A4; clear; intros. OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia. }
  assert (SHM : shad (aregion L c) <= shad AB /\ shad UB + g + room <= shad (aregion L c) + shlen (c_mapped_user (get_cls st c))).
  { rewrite GR7, GR2, GR1. unfold shad, shlen, ASHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    fold S in NSZ. subst room. generalize G4 G5 A1 N NSZ RSR RSM NS RZR RZC G3 EUB REG8; clear; intros.
    destruct RZC as [E|[E|E]]; rewrite E in *; destruct (Z.eqb_spec (n mod 8) 0); OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia. }
  destruct SHM as [SHM1 SHM2].
  assert (RSAf : rng RNG (shad AB) 1) by (eapply rng_sub'; [exact RSREG|]; generalize SHM1 SHM2 GR3 GR4 GR5 GR7; clear; intros; lia).
idtac "MK10".
  assert (RSUf : rng RNG (shad UB) (shlen (n - n mod 8))).
  { eapply rng_sub'; [exact RSREG|]. fold g. generalize SHM1 SHM2 GR3 GR4 GR5 GR7. clear. intros. lia. }
  assert (RSPf : n mod 8 <> 0 -> rng RNG PG 1).
  { intros NE. eapply rng_sub'; [exact RSREG|]. subst PG.
    assert (R1 : room = 1) by (subst room; generalize NE; clear; intros NE; destruct (Z.eqb_spec (n mod 8) 0); [exfalso; exact (NE ltac:(assumption)) | reflexivity]).
    rewrite R1 in SHM2. generalize SHM1 SHM2 GR3 GR4 GR7; clear; intros. lia. }
idtac "MK11".
  assert (SB34 : 0 <= shlen (n - n mod 8) <= 56 /\ PG + 1 <= 0x10007fff8000).
  { subst PG. fold g. rewrite GR7. generalize GR2 GR6 GR9 GR3 GR5 N; clear; intros. split; [OSSVerify.Proofs.zstd.zstd_frame_info.lib.Lib.LiaTuning.dmlia| lia]. }
  destruct SB34 as [SB3 SB4].
idtac "MK12".
  assert (RCTX4 : rng RNG (al_ctx L) 4096) by (eapply rng_sub'; [exact RCTX|]; clear; lia).
  assert (DJC4 : al_ctx L + 4096 <= AB \/ AB + 65536 <= al_ctx L) by (generalize DJC; clear; intros; lia).
  assert (CNT16 : 0 < cnt <= 16).
  { unfold max_count in CNTB. generalize POS HCNT CNTB MC16; clear. destruct (a_cinit st); intros; lia. }
  assert (PGE : PG = shad UB + shlen (n - n mod 8)) by reflexivity.
  (* [comment removed for export] *)
  rewrite (amalloc_fast_eq RESV st n c N HC0 ltac:(rewrite HCNT; exact POS)). rewrite HCNT.
  apply implS_ret.
  eapply evtF_mono.
  { eapply (malloc_fast_spec DI L RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m n (al_t L) c cnt (al_space_beg L) AB UB PG room lo b0 b1 szh szl ctxj
              (al_top L) (al_bot L) (Z_to_bv 64 (max_count st c)) (Z_to_bv 64 S) stj (Z_to_bv 64 (acompact c k)) j1 j2 (Z_to_bv 8 0xfa)
              chunks sj sjunk uj tr).
    all: try lazymatch goal with
         | |- stk _ _ _ _ => exact ST
         | |- mem_inv _ _ => exact MI
         | |- allocA_cells _ _ _ => unfold allocA_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- poison_cells _ => unfold poison_cells; repeat (lazymatch goal with |- rw_cells _ _ _ _ => idtac | |- _ /\ _ => split end)
         | |- ADEPOT _ _ _ => exact HD
         | |- uchain _ _ _ _ _ _ _ => exact UC
         | |- In _ _ => exact TRU
         | |- u64arr _ _ _ _ => exact STATS
         | |- u32arr _ _ _ _ => exact CH
         | |- nth_error _ _ = _ => exact NTH
         | |- (16 < _) -> _ => let R16 := fresh in intros R16; exact (proj1 (LH R16))
         | |- ~ _ -> rng _ _ _ => exact RSPf
         | |- ~ _ -> _ => let NE := fresh in intros NE; apply SHP; subst room; generalize NE; clear; intros NE; destruct (Z.eqb_spec (n mod 8) 0); [exfalso; exact (NE ltac:(assumption)) | reflexivity]
         end.
    all: try lazymatch goal with
         | |- rw_cells _ _ (_ + -16) _ => exact HDR
         | |- rw_cells _ _ (shad _) [C1 _] => exact SHA
         | |- rw_cells _ _ (shad _) [CB _ _] => exact SHU
         | |- rw_cells _ _ _ [CB _ _] => exact UJ
         | |- rw_cells _ _ (_ + 2784) _ => exact STS
         | |- rw_cells _ _ _ _ => assumption
         | |- rng _ _ _ => assumption
         | |- _ \/ _ => first [exact DJT | exact DJN | exact DJS | exact DJC4 | unboxed CL5 | unboxed DL7 | unboxed DL8 | unboxed DL9 | unboxed DL10]
         | |- @eq Z _ _ => first [assumption | reflexivity | exact HABf | exact PGE | subst room; reflexivity]
         | |- @eq word _ _ => first [assumption | reflexivity]
         end.
    all: try assumption.
    all: try (generalize N NR LO BOT TOP STK1 STK2 STK3 SP1 SP2 SP4 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 DL1 DL2 DL3 DL4 DL5 DL6
                         G1 G2 G3 G4 G5 EUB ES SZC NSZ NS RSR RZR GR3 GR7 GR8 GR9 SB3 SB4 B1 POS HCNT CNT16 ACK1 ACK2 KS0 KS1 HC0 C16 LTR RA4;
              clear; intros; rewrite ?HC0 in *; unfold AIMG_HI, AMALLOC_STACK, AREQMAX, UDEPTH, K_SPACE_SIZE, K_SPACE_EXTRA in *; lia).
    all: match goal with |- ?G => idtac "REMM" G end. }
  cbv beta. intros ms' PM.
  rewrite !a_next_put_cls, !a_live_put_cls.
  cbv delta [PG g grz room] in PM, SHpre, SHsuf. subst UB. subst AB.
  eapply (STORE L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X n lo c cnt k b1
            (Z_to_bv 64 (max_count st c)) (Z_to_bv 64 (size_of_class c))).
  all: try lazymatch goal with
       | |- malloc_fast_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact PM
       | |- alayout_ok _ => exact ALO
       | |- arng _ _ _ => split; [exact RIMG|]; split; [exact RT4|]; split; [exact RCTX|]; split; [exact RNO|]; split; [exact RST|]; split; [exact RRI|]; split; [exact RFK|]; split; [exact RSFK|]; split; [exact RDTLS|]; split; [exact RCLS|]; split; [exact RPA|]; split; [exact RSECS| exact RPSH]
       | |- AFK _ _ _ => exact HFK
       | |- AREP _ _ _ _ _ => exact AR
       | |- ablocks _ _ _ _ => exact BL
       | |- nth_error _ _ = _ => exact NK
       | |- busy_of _ _ _ = _ => exact NB
       | |- (16 < _) -> _ => let R16 := fresh in intros R16; exact (proj2 (LH R16))
       | |- junk_at _ (_ + 2768) _ => exact CSa
       | |- junk_at _ (_ + 2792) _ => exact CSc
       | |- junk_at _ _ _ => first [exact TL | rewrite ES; exact TL]
       | |- fill_at _ (_ + 1) _ _ => exact SHpre
       | |- fill_at _ _ _ _ => first [exact SHsuf | rewrite ES; exact SHsuf]
       end.
  all: try assumption.
  all: try reflexivity.
  all: try (generalize N KR B1 LO BOT STK3 POS; clear; intros; unfold AMALLOC_STACK in *; lia).
  all: match goal with |- ?G => idtac "REMS" G end.
Qed. Local Ltac2 Set LiaHints.tbl := fun () => "".
End S.
End CANSEC1.
