(*                      (                        , owner; split                             ;                   ; api r2
           , ASan+UBSan pin 82286177, lps         ): D17b/DUAU/Tr2/AsanW/F_arta.v =               r14 (                         ,
   TOOLS         ) of the placed DUA r2 text                             (md5                                 , 0 replay lines): module paths D17b.DUA -> D17b.DUAU, AddrA ->
   AddrAU, DAImg -> DAUImg; FrameShA is NOT ported to AU (                     ): its Require is re-pointed to the placed AU D17b.DUAU.Tr2.AsanW ARepFrame, AU's     home of shad_div (same statement and proof;                       ). REVIEW-GOT AddrAU.a_..MaybeReleaseToOS.._1 is the AU .got cell sec_got_lo + 0x40 holding &PageSizeCached (AddrAU's data comment; on DUA the same offset). The walks are kernel-checked against the AU image (the cold build). The ASan headers
   follow. *)
(* reloc14 3c6e1755f880f24e9b9f1cfe0960ce23 *)
(* mmap-port (           W7 is mmap-port's): W7, SizeClassAllocator64::ReturnToAllocator(mapper, stat, class_id, chunks,
   n_chunks), against ARecycleS r7's rta_stmtA (arec6b's, with mmap-port's rta_ret fix (x), plus r7's (y1) / (y2) / (y3):
   the chunk array apart from the stats words and the free array's shadow; 4 * num_freed <= mapped_free_array). The region's
   sanitizer::Mutex taken (a CAS from 0 to the writer bit), EnsureFreeArraySpace (F_aensure.ensure_spec), the chunks
   copied to the free array at num_freed, num_freed and the region's freed counter raised, MaybeReleaseToOS's early
   return (the release interval is -1), the mutex released (a CAS back to 0). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*           r2: addr! for (addr! LibA.Shadow.KHIGH) *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree AsanCtrl AsanEmbed AsanCtrlProps AsanCtrlSt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg ABase AQConst ABytes AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AKit AKit2 AKitQ ARep ARepQ ARepFrame ARepQP ARepKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARecycleS F_aensure F_agetfrom.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import RunDraw StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ARepFrame.   (*           r2: shad_div lives in FrameShA *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac norm_addr H := match type of H with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in H end.

Section CANSEC1. Context {rc : runConstT}.

(** MaybeReleaseToOS(this, mapper, class_id, force = false) ([a1115]): ClassIdToSize, the page size (cached), the region's
    num_freed and freed counters against a page, then the release interval: -1, so it returns. Its frame is the only
    write *)
Lemma mrtos_ret : forall RNG (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 (a1 a4 a5 a6 a7 : word) (F : bvmap 5 word) fc (m : amem) (lo SB c nfn : Z) (junk40 : list byte) (w80 w88 : word),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 80 -> mem_inv asegs m ->
  rw_cells asegs m (AINSTANCE + 48) [C8 (Z_to_bv 64 SB)] ->
  rw_cells asegs m (AINSTANCE + 40) [C4 (Z_to_bv 64 4294967295)] ->
  rw_cells asegs m AddrAU.a__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16MaybeReleaseToOSEPNS_12MemoryMapperIS5_EEmb_1 [C8 (Z_to_bv 64 AddrAU.d__ZN11__sanitizer14PageSizeCachedE)] -> rw_cells asegs m AddrAU.d__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)] ->
  1 <= c < 32 -> (addr! LibA.Shadow.KHIGH) <= SB -> SB + 4096 <= ATOP ->
  rw_cells asegs m (SB + c * 128 + 16) [C8 (Z_to_bv 64 nfn); CB 40 junk40] -> 0 <= nfn < 2^64 ->
  rw_cells asegs m (SB + c * 128 + 80) [C8 w80; C8 w88] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (SB + c * 128) 128 ->
  (forall (m' : amem) (a0' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word),
      munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
      stk asegs m' lo (bv_unsigned sp) ->
      Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3' t4' t5' t6')
            F (ret_pc ra) fc None m' (seg_rom asegs))) ->
  evtF asegs RNG Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 AINSTANCE) a1 (Z_to_bv 64 c) (Z_to_bv 64 0) a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrAU.f__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE16MaybeReleaseToOSEPNS_12MemoryMapperIS5_EEmb) fc None m (seg_rom asegs)).
Proof.
  intros until w88. intros ST CEIL LO MI I48 I40 GOT PSZ HC SB1 SB2 NF NFB S80 RIMG RSTK RRI KONT.
  pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
  pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  unfold AINSTANCE in *. norm_addr I48. norm_addr I40.
  word_range sp SPR.
  carve_frame 80%nat ST.
  do 10 step.                                  (* add sp,-80; sd ra / s0 .. s7 *)
  do 4 step.                                   (* mv s5,a3; mv s1,a2; mv s0,a1; mv s3,a0 *)
  step.                                        (* ld s6,48(a0) *)
  step. step.                                  (* li a0,31; sll a1,a2,7 *)
  setreg 11 (Z_to_bv 64 (c * 128)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
  (* beq a2,a0 (class 31: li s2,64; j) / li a0,16; bltu a0,s1 (17 <= c: the size from the class) / sll s2,s1,5; j *)
  step. if_cases K0; zify_cond K0; [step; step| step; step; if_cases K1; zify_cond K1; [do 9 step| step; step]].
  all: step; step; step.                       (* auipc a0; ld s4,1372(a0); ld a0,0(s4) *)
  all: step.                                   (* add s6,s6,a1 *)
  all: step; if_lit.                           (* beqz a0: the page size is cached *)
  all: step; step.                             (* ld s4,16(s6); mul a1,s4,s2 *)
  (* bgeu a1,a0: then ld 80 / 88, sub, mul, bltu a1,a0 (return) or bnez s5 (force = 0), lw a1,40(s3), bltz a1
     (the interval is -1: return); else         *)
  all: step; if_cases K2;
       [ step; step; step; step; step; if_cases K3; [idtac| step; if_lit; step; rewrite ?sx32_lit by lia; step; if_lit]
       | step ].
  all: do 9 step; step; step.                  (* the reloads; add sp,80; ret *)
  all: release_frame FR ST (bv_unsigned sp); apply evtF_done; eapply KONT; eassumption.
Qed.

(** n junk words as a u32 array *)
Fixpoint w32_of_bytes (bs : list byte) : list word :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest => le_bytes_to_word [b0; b1; b2; b3] :: w32_of_bytes rest
  | _ => []
  end.

Lemma w32_of_bytes_ok : forall k bs, length bs = (4 * k)%nat ->
  u32s (w32_of_bytes bs) = bs /\ length (w32_of_bytes bs) = k.
Proof.
  induction k as [|k IH]; intros bs L.
  - destruct bs; [split; reflexivity| cbn in L; lia].
  - destruct bs as [|b0 [|b1 [|b2 [|b3 rest]]]]; cbn in L; try lia.
    destruct (IH rest ltac:(lia)) as [U Lk].
    cbn [w32_of_bytes u32s length]. rewrite le4_of_bytes by reflexivity. cbn. rewrite U, Lk. split; reflexivity.
Qed.

Lemma u32arr_of_junk : forall m A k, junk_at m A (4 * Z.of_nat k) ->
  exists ws, u32arr asegs m A ws /\ length ws = k.
Proof.
  intros m A k [bs [[WF BA] WR]]. cbn in WF. destruct WF as [L _].
  destruct (w32_of_bytes_ok k bs ltac:(lia)) as [U Lk]. exists (w32_of_bytes bs).
  split; [|exact Lk]. split.
  - rewrite U. cbn [cells_bytes cbytes app] in BA. rewrite app_nil_r in BA. exact BA.
  - rewrite Lk. cbn [cells_size csize Nat.add] in WR. rewrite Nat.add_0_r, Z2Nat.id in WR by lia. exact WR.
Qed.

(** a sign-extended word stores the same four bytes (Malloc/F_free_C.le4_sx32, local) *)
Lemma arta_mod64_32 z : (z mod 2^64) mod 2^32 = z mod 2^32.
Proof.
  change (2^64) with (2^32 * 2^32). rewrite (Z.mod_eq z (2^32 * 2^32)) by lia.
  replace (z - 2^32 * 2^32 * (z / (2^32 * 2^32))) with (z + (- (2^32 * (z / (2^32 * 2^32)))) * 2^32) by ring.
  apply Z_mod_plus_full.
Qed.

Lemma arta_le4_congr (a b : word) : bv_unsigned a mod 2^32 = bv_unsigned b mod 2^32 -> le4 a = le4 b.
Proof.
  intros E. unfold le4.
  rewrite <- (Z_to_le_bytes_mod 4 (bv_unsigned a) 32), <- (Z_to_le_bytes_mod 4 (bv_unsigned b) 32) by (cbn; lia).
  rewrite E. reflexivity.
Qed.

Lemma arta_le4_sx32 (v : word) : le4 (sx32 v) = le4 v.
Proof.
  apply arta_le4_congr. unfold sx32. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite arta_mod64_32.
  assert (SW : forall z, bv_swrap 32 z = (z + 2^31) mod 2^32 - 2^31) by (intros; reflexivity). rewrite SW.
  set (u := bv_unsigned v) in *. clearbody u. Z.div_mod_to_equations. lia.
Qed.

(** ReturnToAllocator's copy loop ([a1115]): lw a1,0(s6); add s6,s6,4; sw a1,0(s9); add s9,s9,4; bne s6,a0
    (F_agetfrom.copy_loop_spec's proof, at this loop's registers) *)
Lemma rta_copy : forall RNG (d : nat) (i n SRC DST : Z) (src ws0 : list word)
    ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : amem),
  d = Z.to_nat (n - i) ->
  0 <= i < n -> length src = Z.to_nat n -> length ws0 = Z.to_nat n ->
  u32arr asegs m SRC src ->
  u32arr asegs m DST (firstn (Z.to_nat i) src ++ skipn (Z.to_nat i) ws0) ->
  mem_inv asegs m ->
  0 <= SRC -> SRC + 4 * n <= 2^64 -> 0 <= DST -> DST + 4 * n <= 2^64 ->
  (SRC + 4 * n <= DST \/ DST + 4 * n <= SRC) ->
  (forall k, 0 <= k < n -> rng RNG (SRC + 4 * k) 4) -> rng RNG DST (4 * n) ->
  evtF asegs RNG (fun ms' => exists a1' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (SRC + 4 * n)) a1' a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                    (Z_to_bv 64 (SRC + 4 * n)) s7 s8 (Z_to_bv 64 (DST + 4 * n)) s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17ReturnToAllocatorEPNS_12MemoryMapperIS5_EEPNS_14AllocatorStatsEmPKjm + 0x190)) fc None m' (seg_rom asegs)
      /\ munch [(DST, DST + 4 * n)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ u32arr asegs m' SRC src /\ u32arr asegs m' DST src)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (SRC + 4 * n)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
             (Z_to_bv 64 (SRC + 4 * i)) s7 s8 (Z_to_bv 64 (DST + 4 * i)) s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (AddrAU.f__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17ReturnToAllocatorEPNS_12MemoryMapperIS5_EEPNS_14AllocatorStatsEmPKjm + 0x17c)) fc None m (seg_rom asegs)).
Proof.
  intros RNG d. induction d as [|d IH]; intros until m; intros HD I LS LW SRCA DSTA MI S0 S1 D0 D1 DJ RS RDS; [lia|].
  pose proof (munch_refl [(DST, DST + 4 * n)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  destruct (nth_error src (Z.to_nat i)) as [w|] eqn:NTH; [| apply nth_error_None in NTH; exfalso; lia].
  assert (LD : length (firstn (Z.to_nat i) src ++ skipn (Z.to_nat i) ws0) = Z.to_nat n)
    by (rewrite length_app, length_firstn, length_skipn; lia).
  pose proof (u32arr_read asegs _ _ src i w (wa (SRC + 4 * i)) SRCA NTH ltac:(lia) eq_refl) as RD.
  pose proof (RS i ltac:(lia)) as RS1.
  step. clear RD RS1.                                    (* lw a1,0(s6) *)
  zstep.                                                (* add s6,s6,4 *)
  setreg 22 (Z_to_bv 64 (SRC + 4 * (i + 1))) ltac:(f_equal; clear; lia).
  pose proof (u32arr_store_ok asegs m DST _ i (wa (DST + 4 * i)) DSTA ltac:(rewrite LD; lia) eq_refl) as SOK.
  step.                                                  (* sw a1,0(s9) *)
  rewrite arta_le4_sx32.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ ?a (le4 ?v)) _) =>
    let E := lazymatch a with wa ?E => E | Z_to_bv _ ?E => E end in
    pose proof (u32arr_write asegs m DST _ i v DSTA ltac:(rewrite LD; lia)) as DST2;
    replace (DST + 4 * i)%Z with E in DST2 by lia
  end.
  replace (upd (firstn (Z.to_nat i) src ++ skipn (Z.to_nat i) ws0) (Z.to_nat i) w)
     with (firstn (Z.to_nat (i + 1)) src ++ skipn (Z.to_nat (i + 1)) ws0) in DST2.
  2:{ rewrite upd_firstn_skipn by (rewrite LD; lia).
      rewrite firstn_app, firstn_firstn, Nat.min_id, length_firstn.
      replace (Z.to_nat i - Nat.min (Z.to_nat i) (length src))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
      rewrite skipn_app, length_firstn. replace (Datatypes.S (Z.to_nat i) - Nat.min (Z.to_nat i) (length src))%nat with 1%nat by lia.
      rewrite skipn_skipn. replace (1 + Z.to_nat i)%nat with (Z.to_nat (i + 1)) by lia.
      replace (Z.to_nat (i + 1)) with (Datatypes.S (Z.to_nat i)) at 1 by lia.
      rewrite (F_agetfrom.firstn_S_snoc _ _ _ NTH), (skipn_all2 (firstn (Z.to_nat i) src)) by (rewrite length_firstn; lia).
      rewrite <- app_assoc. reflexivity. }
  clear DSTA. store_done. try clear SOK.
  zstep.                                                 (* add s9,s9,4 *)
  setreg 25 (Z_to_bv 64 (DST + 4 * (i + 1))) ltac:(f_equal; clear; lia).
  step. if_cases K; zify_cond K.                         (* bne s6,a0 (the end may be 2^64, so mod 2^64) *)
  all: rewrite ?Z_to_bv_unsigned in K; unfold bv_wrap in K; change (bv_modulus 64) with (2^64) in K.
  - assert (NI : i + 1 < n) by (clear - K I S0 S1; Z.div_mod_to_equations; lia).
    eapply evtF_mono.
    { eapply (IH (i + 1) n SRC DST src ws0); try eassumption; try lia. }
    cbv beta. intros ms' (a1' & m' & -> & MU2 & WM2 & MI2 & SR3 & DS3).
    exists a1', m'. split; [reflexivity|].
    split; [eapply munch_trans; [exact MU| exact MU2]|]. split; [eapply wmono_trans; [exact WM| exact WM2]|].
    split; [exact MI2|]. split; [exact SR3| exact DS3].
  - assert (EI : i + 1 = n) by (clear - K I S0 S1; Z.div_mod_to_equations; lia).
    apply evtF_done. rewrite EI in DST2 |- *. eexists _, _. split; [cbv delta [mkR]; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [assumption|]. rewrite firstn_all2 in DST2 by lia. rewrite skipn_all2 in DST2 by lia.
    rewrite app_nil_r in DST2. exact DST2.
Qed.

(* W7's geometry after EnsureFreeArraySpace (a frame's disjointness or a footprint's inclusion), over the layout facts
   alone: lia over the whole context splits every disjunction in it *)
Local Ltac rta_geo_open :=
  repeat match goal with H : boxed _ |- _ => destruct H as [H] | H : _ /\ _ |- _ => destruct H end;
  unfold K_FREEARR_MAX in *; lia.
Local Ltac rta_geo G := cbn [disjoint_from outside cells_size csize Nat.add]; clear - G; rta_geo_open.
Local Ltac rta_geoC G G2 := cbn [disjoint_from outside cells_size csize Nat.add]; clear - G G2; rta_geo_open.
(* a cell list / a junk range carried across a munch, its disjointness by rta_geo *)
Local Ltac xcells H MU WM G := let H' := fresh "X" in
  pose proof (cells_frame _ _ _ _ _ H MU WM) as H'; specialize (H' ltac:(rta_geo G)); clear H; rename H' into H.
Local Ltac xjunk H MU WM G := let H' := fresh "X" in
  pose proof (junk_frame _ _ _ _ _ H MU WM) as H'; specialize (H' ltac:(intros _; rta_geo G)); clear H;
  rename H' into H.

Theorem rta_spec : ARecycleS.rta_stmtA.
Proof.
  unfold ARecycleS.rta_stmtA. intros until sj. cbv zeta.
  intros ST CEIL LO MI TP E0 E3 E4 E5 NPOS M3 REG FA LFR U32 CHF CHR CHS CHT CHSH USJ LSJ AZ SBE HC MFA1 MFA2 NF4 NFM
    SP1 SP2 SP3 CX1 CX2 TT1 TT2 D1 D2 D3 RIMG RSTK RCTX RTT RRI RFA RCH AIC TIC KONT.
  subst a0 a3 a4 a5 tp. unfold ARecycleS.RTA_STK in LO, CHS.
  pose proof ATOP_lo as ATLO. pose proof ATOP_hi as ATHI.
  pose proof M3 as M30. destruct M30 as (PCc & RCm & C1c & C2c & T88 & TSD & CTc & ISB & IREL & ISE & IPRE).
  pose proof RCm as (Q1 & Q2 & _ & _ & _).
  assert (RIE : aregion_info L c = al_space_beg L + 137438953472 + c * 128)
    by (unfold aregion_info, K_SPACE_SIZE, ARI_STRIDE; change (2^37) with 137438953472; reflexivity).
  assert (FAE : afreearr L c = al_space_beg L + c * 4294967296 + 3758096384)
    by (unfold afreearr, aregion, K_REGION, K_FREEARR_OFF; reflexivity).
  pose proof REG as REG0. unfold aregion_cells in REG0. cbv zeta in REG0. rewrite RIE in REG0.
  destruct REG0 as (RG0 & RG1 & RGJ1 & RG68 & RGJ2).
  unfold K_SPACE_SIZE, K_SPACE_EXTRA, K_ALIGN, K_NUM_CLASSES, AIMG_HI, AINSTANCE in *.
  change (2^37) with 137438953472 in *.
  assert (RIM : (al_space_beg L + 137438953472 + c * 128) mod 8 = 0) by (clear - SP3; Z.div_mod_to_equations; lia).
  (* the region info RI and the free array FA as atoms (the load / store solvers want plain addresses) *)
  assert (ERI0 : exists RI, RI = al_space_beg L + 137438953472 + c * 128) by (eexists; reflexivity).
  destruct ERI0 as (RI & ERI). rewrite <- ERI in *.
  assert (EFA0 : exists FAA, FAA = al_space_beg L + c * 4294967296 + 3758096384) by (eexists; reflexivity).
  destruct EFA0 as (FAA & EFA). rewrite <- EFA in *.
  rewrite RIE in RRI, CHR. rewrite FAE in RFA, CHF, CHSH. unfold ARI_STRIDE in RRI, CHR.
  assert (AMOR : amo_aligned AD (Z_to_bv 64 RI) = true)
    by (apply amo_alignedD_intro; [clear - SP1 SP2 HC ATHI ERI; lia| exact RIM]).
  iprefix.
  pose proof (munch_refl [(bv_unsigned sp - 128, bv_unsigned sp); (RI, RI + 8)] m) as MU0.
  pose proof (wmono_refl asegs m) as WM0.
  word_range sp SPR.
  (* what the stores before EnsureFreeArraySpace need not carry: boxed, framed after by MU0 *)
  box U32. box USJ. box AZ. box M3. box REG. box FA. box PCc. box C1c. box C2c. box T88. box TSD. box CTc. box IPRE.
  box RGJ1. box RG68. box RGJ2. box IREL. box Q1. box Q2.
  carve_frame 128%nat ST.
  do 14 step.                                  (* add sp,-128; sd ra / s0 .. s11 *)
  do 5 step.                                   (* mv s5,a5; mv s6,a4; mv s2,a3; mv s3,a1; mv s4,a0 *)
  step. step.                                  (* li a0,0; li s11,1 *)
  step. step.                                  (* ld a2,32(s4); ld s0,48(s4) *)
  step.                                        (* sll a3,a3,7 *)
  setreg 13 (Z_to_bv 64 (c * 128)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
  step.                                        (* sll a4,s2,32 *)
  setreg 14 (Z_to_bv 64 (c * 4294967296)) ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
  do 7 step.                                   (* li a5,7; li a1,-1; sll s8; sll a5; sll s7; add a6; sll a6 *)
  step.                                        (* add s0,s0,a3 *)
  setreg 8 (Z_to_bv 64 RI) ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
  step.                                        (* add a2,a2,a4 *)
  setreg 12 (Z_to_bv 64 (al_space_beg L + c * 4294967296)) ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
  step.                                        (* add s10,a6,-1 *)
  step.                                        (* add s9,a2,a5 *)
  setreg 25 (Z_to_bv 64 FAA) ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
  step.                                        (* ld a3,0(s0): the mutex word, 0 *)
  step. step.                                  (* add a4,s0,8; sd a4,16(sp) *)
  do 4 step.                                   (* sll s11,s11,60; li a7,1500; sll s1,a1,61; add s1,s1,-1 *)
  step. step. if_lit.                          (* and a4,a3,s10; bnez a4 *)
  step. step.                                  (* or a4,a3,s11; and a5,a1,a4 *)
  amo_stepA AMOR.                              (* lr.d.aqrl a4,(s0) *)
  step. if_lit.                                (* bne a4,a3 *)
  amo_stepA AMOR.                              (* sc.d.rl a6,a5,(s0) *)
  step. if_lit.                                (* bnez a6 *)
  step. if_lit.                                (* beq a4,a3 *)
  step.                                        (* ld s1,16(s0): num_freed *)
  step.                                        (* add s7,s1,s5 *)
  setreg 23 (Z_to_bv 64 (c_num_freed (get_cls st c) + Z.of_nat (length ks)))
    ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
  do 3 step.                                   (* mv a0,s4; mv a1,s0; mv a3,s7 *)
  step.                                        (* jal EnsureFreeArraySpace *)
  (* EnsureFreeArraySpace's premises at this memory: the boxed cells framed across W7's frame and the mutex word *)
  assert (FSB : 2147450880 <= shad FAA /\ shad FAA + shlen K_FREEARR_MAX <= 17594333495296)
    by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.shad_div, shlen_div, EFA; unfold K_FREEARR_MAX, ASHOFF; clear - SP2 ATHI HC SP1;
        Z.div_mod_to_equations; lia).
  assert (AFM8 : FAA mod 8 = 0) by (rewrite EFA; clear - SP3; Z.div_mod_to_equations; lia).
  assert (MF8 : c_mapped_free_array (get_cls st c) mod 8 = 0)
    by (unfold K_FREEARR_MAP in MFA2; clear - MFA2; Z.div_mod_to_equations; lia).
  assert (AZB : 2147450880 <= shad (FAA + c_mapped_free_array (get_cls st c))
                /\ shad (FAA + c_mapped_free_array (get_cls st c))
                   + shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c)) <= 17594333495296).
  { rewrite (shad_add_shlen _ _ AFM8).
    assert (E2 : shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))
                 = shlen K_FREEARR_MAX - shlen (c_mapped_free_array (get_cls st c)))
      by (rewrite !shlen_div; unfold K_FREEARR_MAX; clear - MF8; Z.div_mod_to_equations; lia).
    assert (E4 : 0 <= shlen (c_mapped_free_array (get_cls st c))) by (rewrite shlen_div; apply Z.div_pos; lia).
    rewrite E2. clear - FSB E4. lia. }
  unfold sclr, KLS in TT1, CX1.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    unbox M3; assert (M31 : F_aensure.m3_cells L mm)
      by (eapply (F_aensure.m3_cells_frame L m mm _ M3 MU0 WM0); unfold AIMG_HI, AIMG_LO;
          repeat (apply Forall_cons; [cbn [fst snd]; split; clear - ERI SP1 SP2 HC D2 CX2 CEIL LO SPR; lia|]);
          apply Forall_nil);
    unbox USJ; assert (USJ1 : u64arr asegs mm (al_t L + 2800) sj)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u64arr_frame; [exact USJ| exact MU0| exact WM0|]; rewrite LSJ; change (8 * Z.of_nat 46) with 368;
          cbn [disjoint_from]; clear - ERI SP1 SP2 HC D3 TT2 CEIL LO SPR; lia);
    unbox AZ; rewrite FAE in AZ; assert (AZ1 : azero mm (shad (FAA + c_mapped_free_array (get_cls st c)))
                                                 (shlen (K_FREEARR_MAX - c_mapped_free_array (get_cls st c))))
      by (eapply azero_frame; [exact AZ| exact MU0| exact WM0|]; intros _; cbn [disjoint_from];
          clear - AZB ERI SP1 SP2 HC CEIL LO SPR ATLO; lia)
  end.
  ihere.
  eapply (F_aensure.ensure_spec RNG k Q) with (L := L) (st := st) (c := c) (lo := lo) (sj := sj).
  all: try first [ exact ST | exact CEIL | exact MI | reflexivity | exact M31 | exact USJ1 | exact LSJ | exact AZ1
                 | exact SBE | exact HC | exact SP1 | exact SP2 | exact SP3 | exact CX1 | exact CX2 | exact TT1
                 | exact TT2 | exact D1 | exact D2 | exact D3 | exact RIMG | exact RCTX | exact RTT | exact AIC
                 | exact TIC | exact MFA2 | exact MFA1 | exact NF4 ].
  all: try (lazymatch goal with
    | |- stk _ _ _ (bv_unsigned (Z_to_bv 64 _)) => rewrite unsigned_lit by lia; exact ST
    | |- _ <= bv_unsigned (Z_to_bv 64 _) - _ => rewrite unsigned_lit by lia; clear - LO SPR CEIL ATLO; lia
    | |- @eq word _ _ => rewrite RIE; reflexivity
    | |- rw_cells _ _ (aregion_info _ _ + 16) _ => rewrite RIE; exact RG1
    | |- azero _ _ _ => rewrite FAE; exact AZ1
    | |- 0 <= _ + Z.of_nat _ => lia
    | |- rng _ _ (bv_unsigned (Z_to_bv 64 _) - _) =>
        rewrite unsigned_lit by lia; eapply rng_sub; [exact RSTK| lia| lia]
    | |- rng _ (aregion_info _ _) _ => rewrite RIE; exact RRI
    end).
  all: lazymatch goal with |- forall _, _ => idtac | |- ?g => idtac "PREM" g end.
  intros st2 RNG' mE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' ENS.
  pose proof ENS as ENS0. unfold F_aensure.ensure_ret in ENS0. cbv zeta in ENS0.
  destruct ENS0 as (FPL & new & sj' & ECASE & NEWB & NEWL & NEWM & MUE & WME & MIE & STE & RGE & USJE & LSJE & AZE & M3E).
  rewrite RIE in MUE, RGE. rewrite FAE in ECASE, MUE, AZE.
  rewrite unsigned_lit in MUE, STE by lia.
  iprefix.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
    replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
  (* sizes and the free array's geometry *)
  pose proof NF4 as NF4'. pose proof NEWB as NEWB'. pose proof MFA1 as MFA1'. pose proof NEWM as NEWM'.
  unfold K_FREEARR_MAX, K_FREEARR_MAP in NF4', NEWB', MFA1', NEWM'.
  assert (NFP : 0 <= c_num_freed (get_cls st c)) by (rewrite <- LFR; lia).
  assert (NEW8 : new mod 8 = 0) by (clear - NEWM'; Z.div_mod_to_equations; lia).
  unbox U32. pose proof U32 as U32B. destruct U32B as [_ (CH0 & CH1 & _)].
  assert (CHB : CH + 4 * Z.of_nat (length ks) <= 2^64) by (rewrite ?u32s_length, ?length_map in CH1; lia).
  clear CH1.
  assert (SHM : shad (FAA + c_mapped_free_array (get_cls st c)) = shad FAA + shlen (c_mapped_free_array (get_cls st c)))
    by (apply shad_add_shlen; exact AFM8).
  assert (SHL : shlen new = shlen (c_mapped_free_array (get_cls st c)) + shlen (new - c_mapped_free_array (get_cls st c)))
    by (rewrite !shlen_div; clear - MF8 NEW8 NEWL; Z.div_mod_to_equations; lia).
  assert (SHK : shlen new <= shlen K_FREEARR_MAX)
    by (rewrite !shlen_div; unfold K_FREEARR_MAX; clear - NEWB'; Z.div_mod_to_equations; lia).
  assert (SH0 : 0 <= shlen (c_mapped_free_array (get_cls st c))) by (rewrite shlen_div; apply Z.div_pos; lia).
  assert (SH1 : 0 <= shlen (new - c_mapped_free_array (get_cls st c))) by (rewrite shlen_div; apply Z.div_pos; lia).
  unfold iclr, AIMG_LO, AIMG_HI in TIC.
  pose proof (conj SP1 (conj SP2 (conj HC (conj EFA (conj ERI (conj ATHI (conj ATLO (conj CEIL (conj LO (conj SPR
    (conj D3 (conj TT1 (conj TT2 (conj FSB (conj SHM (conj SHL (conj SHK (conj SH0 (conj SH1 (conj NFP (conj NFM
    (conj NF4' (conj MFA1' (conj NEWL (conj NEWB' TIC))))))))))))))))))))))))) as GEO.
  pose proof (conj CHF (conj CHR (conj CHS (conj CHT (conj CHSH (conj CH0 CHB)))))) as GEOC.
  (* the disjunctions boxed: lia in the step tactics would split them all *)
  box GEO. box GEOC. box CHF. box CHR. box CHS. box CHT. box CHSH. box D1. box D2. box D3. box TT1. box CX1. box TIC.
  (* the free array's parts at mE: apart from W7's frame, the mutex word and EnsureFreeArraySpace's writes (y3) *)
  unbox FA. pose proof FA as FA0. unfold afreearray in FA0. cbv zeta in FA0. rewrite FAE in FA0.
  destruct FA0 as (FAU & FAJ & FAS).
  assert (FAUE : u32arr asegs mE FAA (map (fun k0 => Z_to_bv 64 (acompact c k0)) (xc_free (x_cls X c)))).
  { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact FAU| exact MU0| exact WM0|]| exact MUE| exact WME|];
      rewrite length_map, LFR; rta_geo GEO. }
  assert (FAJE : junk_at mE (FAA + 4 * c_num_freed (get_cls st c))
                   (c_mapped_free_array (get_cls st c) - 4 * c_num_freed (get_cls st c))).
  { eapply junk_frame; [eapply junk_frame; [exact FAJ| exact MU0| exact WM0|]| exact MUE| exact WME|];
      intros _; rta_geo GEO. }
  assert (FASE : junk_at mE (shad FAA) (shlen (c_mapped_free_array (get_cls st c)))).
  { eapply junk_frame; [eapply junk_frame; [exact FAS| exact MU0| exact WM0|]| exact MUE| exact WME|];
      intros _; rta_geo GEO. }
  (* EnsureFreeArraySpace's two cases as one: junk up to new, its shadow junk, new in the footprint *)
  assert (JD : junk_at mE (FAA + 4 * c_num_freed (get_cls st c)) (new - 4 * c_num_freed (get_cls st c))
            /\ junk_at mE (shad FAA) (shlen new) /\ rng RNG' FAA new
            /\ get_cls st2 c = cls_set_mapped_free_array new (get_cls st c)).
  { destruct ECASE as [(E1 & E2 & E3 & E4) | (E1 & E2 & E3 & ZC & FS & RG1' & RG2' & FBW)].
    - subst st2 RNG'. rewrite E2. split; [exact FAJE|]. split; [exact FASE|]. split; [exact RFA|].
      destruct (get_cls st c); reflexivity.
    - split; [|split; [|split]].
      + replace (new - 4 * c_num_freed (get_cls st c)) with
          ((c_mapped_free_array (get_cls st c) - 4 * c_num_freed (get_cls st c))
           + (new - c_mapped_free_array (get_cls st c))) by lia.
        apply junk_merge; [exact FAJE| | lia| lia].
        replace (FAA + 4 * c_num_freed (get_cls st c) + (c_mapped_free_array (get_cls st c) - 4 * c_num_freed (get_cls st c)))
          with (FAA + c_mapped_free_array (get_cls st c)) by lia.
        pose proof (junk_of_cells _ _ _ ZC) as ZJ. cbn [cells_size csize] in ZJ.
        rewrite Nat.add_0_r, Z2Nat.id in ZJ by lia. exact ZJ.
      + rewrite SHL. apply junk_merge; [exact FASE| | lia| lia]. rewrite <- SHM. exact (fill_is_junk _ _ _ _ FS).
      + replace new with (c_mapped_free_array (get_cls st c) + (new - c_mapped_free_array (get_cls st c))) by lia.
        apply rng_merge; [exact FBW| lia| lia| eapply rng_fp_le; [exact FPL| exact RFA]| exact RG1'].
      + rewrite E3. apply get_cls_put_cls_eq. }
  destruct JD as (JD & JS & RFAN & GS2).
  clear ECASE.
  assert (JD2 : junk_at mE (FAA + 4 * c_num_freed (get_cls st c)) (4 * Z.of_nat (length ks))
             /\ junk_at mE (FAA + 4 * c_num_freed (get_cls st c) + 4 * Z.of_nat (length ks))
                  (new - 4 * (c_num_freed (get_cls st c) + Z.of_nat (length ks)))).
  { apply junk_split; [| lia| lia].
    replace (4 * Z.of_nat (length ks) + (new - 4 * (c_num_freed (get_cls st c) + Z.of_nat (length ks))))
      with (new - 4 * c_num_freed (get_cls st c)) by lia. exact JD. }
  destruct JD2 as (JD1 & JTL).
  destruct (u32arr_of_junk mE _ (length ks) JD1) as (ws0 & DSTU & LW0).
  (* beqz a0 (true); beqz s5 (0 < n); s9 = FA + 4 num_freed; a0 = CH + 4 n *)
  step. if_lit.
  step. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia; [exfalso; lia | ].   (*           SPEED: the taken branch only *)
  step.                                        (* sll s1,s1,2 *)
  setreg 9 (Z_to_bv 64 (4 * c_num_freed (get_cls st c)))
    ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
  step.                                        (* add s9,s9,s1 *)
  setreg 25 (Z_to_bv 64 (FAA + 4 * c_num_freed (get_cls st c) + 4 * 0))
    ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
  step.                                        (* sll a0,s5,2 *)
  setreg 10 (Z_to_bv 64 (4 * Z.of_nat (length ks)))
    ltac:(rewrite unsigned_lit by lia; rewrite Z.shiftl_mul_pow2 by lia; f_equal; lia).
  step.                                        (* add a0,s6,a0 *)
  setreg 10 (Z_to_bv 64 (CH + 4 * Z.of_nat (length ks))) ltac:(rewrite ?unsigned_lit by lia; f_equal; lia).
  setreg 22 (Z_to_bv 64 (CH + 4 * 0)) ltac:(f_equal; lia).
  setreg 25 (Z_to_bv 64 (FAA + 4 * c_num_freed (get_cls st c) + 4 * 0)) ltac:(f_equal; lia).
  (* the copy loop: the n chunks to the free array at num_freed (rta_copy) *)
  eapply evtF_cut.
  { eapply (rta_copy RNG' (Z.to_nat (Z.of_nat (length ks) - 0)) 0 (Z.of_nat (length ks)) CH
            (FAA + 4 * c_num_freed (get_cls st c)) (map (fun k0 => Z_to_bv 64 (acompact c k0)) ks) ws0).
    (*           SPEED: lia only on the arithmetic premises (a failing lia over this context costs seconds) *)
    all: try first [ reflexivity | exact MIE
                   | lazymatch goal with
                     | |- @eq nat (length (map _ _)) _ => rewrite length_map; lia
                     | |- (_ <= _ < _)%Z => lia | |- (_ <= _ <= _)%Z => lia | |- (_ <= _)%Z => lia | |- (_ < _)%Z => lia
                     | |- @eq nat _ _ => lia | |- @eq Z _ _ => lia
                     end ].
    all: try (lazymatch goal with
      | |- length (map _ _) = _ => rewrite length_map; lia
      | |- u32arr _ _ _ _ =>
          first [ cbn [Z.to_nat firstn skipn app]; exact DSTU
                | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact U32| exact MU0| exact WM0|]| exact MUE| exact WME|];
                  rewrite length_map; rta_geoC GEO GEOC ]
      | |- forall _, _ => intros k0 Hk; eapply rng_sub; [eapply rng_fp_le; [exact FPL| exact RCH]| lia| lia]
      | |- rng _ _ _ => eapply rng_sub; [exact RFAN| lia| lia]
      | |- _ \/ _ => clear - GEOC NF4' NFP EFA; destruct GEOC as [(CHF' & _)]; unfold K_FREEARR_MAX in *; lia
      end).
    all: lazymatch goal with |- ?g => idtac "CPREM" g end. }
  intros ms' (a1'' & m1 & -> & MUC & WMC & MIC & SRC1 & DST1).
  clear SRC1 MI MIE. box DST1.
  (* the cells W7 walks next, carried to m1 *)
  xcells FR MUE WME GEO. xcells FR MUC WMC GEO.
  xcells RG0 MUE WME GEO. xcells RG0 MUC WMC GEO.
  xcells RGE MUC WMC GEO.
  xcells ISE MUE WME GEO. xcells ISE MUC WMC GEO.
  unbox IREL. xcells IREL MU0 WM0 GEO. xcells IREL MUE WME GEO. xcells IREL MUC WMC GEO.
  unbox Q1. xcells Q1 MU0 WM0 GEO. xcells Q1 MUE WME GEO. xcells Q1 MUC WMC GEO.
  unbox Q2. xcells Q2 MU0 WM0 GEO. xcells Q2 MUE WME GEO. xcells Q2 MUC WMC GEO.
  unbox RGJ2. xjunk RGJ2 MU0 WM0 GEO. xjunk RGJ2 MUE WME GEO. xjunk RGJ2 MUC WMC GEO.
  unbox RGJ1. xjunk RGJ1 MU0 WM0 GEO. xjunk RGJ1 MUE WME GEO. xjunk RGJ1 MUC WMC GEO.
  unbox RG68. xcells RG68 MU0 WM0 GEO. xcells RG68 MUE WME GEO. xcells RG68 MUC WMC GEO.
  destruct RGJ1 as (b64 & RGJ1). change (Z.to_nat 4) with 4%nat in RGJ1.
  pose proof (stk_transport_disjoint _ _ _ _ _ _ STE MUC WMC ltac:(rta_geo GEO)) as ST1.
  clear ST STE. rename ST1 into ST.
  destruct (junk_split m1 (RI + 72) 8 48 RGJ2 ltac:(clear; lia) ltac:(clear; lia)) as (J72 & J80).
  destruct (junk_split m1 (RI + 72 + 8) 16 32 J80 ltac:(clear; lia) ltac:(clear; lia)) as (J80a & J96).
  destruct (c8c8_of_junk _ _ J80a) as (w80 & w88 & C80).
  replace (RI + 72 + 8) with (RI + 80) in C80 by (clear; lia).
  replace (RI + 72 + 8 + 16) with (RI + 96) in J96 by (clear; lia).
  clear RGJ2 J80 J80a.
  (* the junk around the counters as cells: the stores below carry cells, not junk_at *)
  destruct J72 as (b72 & J72). destruct J96 as (b96 & J96).
  change (Z.to_nat 8) with 8%nat in J72. change (Z.to_nat 32) with 32%nat in J96.
  pose proof (munch_refl [(bv_unsigned sp - 1024, bv_unsigned sp); (RI, RI + 128)] m1) as MUG.
  pose proof (wmono_refl asegs m1) as WMG.
  pose proof (rng_fp_le _ _ _ _ FPL RRI) as RRI'. pose proof (rng_fp_le _ _ _ _ FPL RSTK) as RSTK'.
  pose proof (rng_fp_le _ _ _ _ FPL RIMG) as RIMG'. box MUC. box WMC.
  step.                                        (* ld a0,80(s0): the region's freed counter *)
  step.                                        (* sd s7,16(s0): num_freed = nf + n *)
  step.                                        (* add a0,a0,s5 *)
  step.                                        (* sd a0,80(s0) *)
  do 4 step.                                   (* mv a0,s4; mv a1,s3; mv a2,s2; li a3,0 *)
  step.                                        (* jal MaybeReleaseToOS *)
  (* MaybeReleaseToOS returns at once (mrtos_ret): its frame below W7's is its only write *)
  pose proof (rw_cells_merge asegs _ (RI + 16) [C8 (Z_to_bv 64 (c_num_freed (get_cls st c) + Z.of_nat (length ks)))]
    [C8 (Z_to_bv 64 new); C8 (Z_to_bv 64 (c_allocated_user (get_cls st c))); C8 (Z_to_bv 64 0);
     C8 (Z_to_bv 64 (c_mapped_user (get_cls st c))); C8 (Z_to_bv 64 0)] [] RGE) as RGM.
  cbn [app cells_size csize Nat.add] in RGM.
  lazymatch goal with |- evtF _ _ ?Qo _ => eapply evtF_cut with (P := fun ms => evtF asegs RNG' Qo ms) end.
  2:{ intros ms' HQ. exact HQ. }
  eapply (mrtos_ret RNG' _) with (SB := al_space_beg L + 137438953472) (c := c) (lo := lo)
    (nfn := c_num_freed (get_cls st c) + Z.of_nat (length ks)).
  all: try first [ exact CEIL | exact MIC | exact ISE | exact IREL | exact Q1 | exact Q2 | exact HC | exact RIMG' ].
  all: try (lazymatch goal with
    | |- stk _ _ _ (bv_unsigned (Z_to_bv 64 _)) => rewrite unsigned_lit by lia; exact ST
    | |- _ <= bv_unsigned (Z_to_bv 64 _) - _ => rewrite unsigned_lit by lia; clear - LO SPR CEIL ATLO; lia
    | |- rng _ _ (bv_unsigned (Z_to_bv 64 _) - _) =>
        rewrite unsigned_lit by lia; eapply rng_sub; [exact RSTK'| lia| lia]
    | |- rng _ _ 128 => replace (al_space_beg L + 137438953472 + c * 128) with RI by (rewrite ERI; ring); exact RRI'
    | |- rw_cells _ _ (_ + 16) _ =>
        replace (al_space_beg L + 137438953472 + c * 128 + 16) with (RI + 16) by (rewrite ERI; ring); exact RGM
    | |- rw_cells _ _ (_ + 80) _ =>
        replace (al_space_beg L + 137438953472 + c * 128 + 80) with (RI + 80) by (rewrite ERI; ring); exact C80
    | |- _ <= _ => lia
    | |- _ /\ _ => lia
    end).
  all: lazymatch goal with |- forall _, _ => idtac | |- ?g => idtac "MPREM" g end.
  intros m4 b0 b1 b2 b3 b4 b5 b6 b7 u0 u1 u2 u3 u4 u5 u6 MU4 WM4 MI4 ST4. cbv beta.
  rewrite unsigned_lit in MU4, ST4 by lia. clear RGM.
  lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
    replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
  (* W7's cells across MaybeReleaseToOS's frame *)
  xcells FR MU4 WM4 GEO. xcells RG0 MU4 WM4 GEO. xcells RGE MU4 WM4 GEO. xcells C80 MU4 WM4 GEO.
  xcells J72 MU4 WM4 GEO. xcells J96 MU4 WM4 GEO. xcells RGJ1 MU4 WM4 GEO. xcells RG68 MU4 WM4 GEO.
  assert (MUG4 : munch [(bv_unsigned sp - 1024, bv_unsigned sp); (RI, RI + 128)] m1 m4).
  { eapply munch_trans; [exact MUG|]. eapply munch_weaken; [|exact MU4].
    intros x Hx. cbn [outside] in Hx |- *. split; [|exact I]. clear - Hx LO SPR CEIL. lia. }
  pose proof (wmono_trans _ _ _ _ WMG WM4) as WMG4.
  clear MUG WMG MU4 WM4 ST MIC. rename MUG4 into MUG. rename WMG4 into WMG. rename ST4 into ST.
  (* the mutex's Unlock: the word is the writer bit alone, so the CAS stores 0 *)
  do 15 step.                                  (* ld a0,0(s0); li a6,-1 ..         *)
  step. step. step. if_lit.                    (* and a1,a0,a2; and t0,a0,a4; bnez a1 *)
  step. step. if_lit.                          (* and a1,a0,a5; beqz a1 *)
  do 7 step. step. if_lit.                     (* and a1,a0,s8 .. srl a1,a1,44; beqz a1 *)
  amo_stepA AMOR. step. if_lit.                (* lr.d.aqrl t1,(s0); bne t1,a0 *)
  amo_stepA AMOR. step. if_lit.                (* sc.d.rl t2,t0,(s0); bnez t2 *)
  step. if_lit.                                (* beq t1,a0 *)
  step. if_lit.                                (* bnez a1 *)
  do 15 step.                                  (* the reloads; add sp,sp,128; ret *)
  release_frame FR ST (bv_unsigned sp). apply evtF_done.
  (* W7's writes after EnsureFreeArraySpace, as rta_ret's munch: the copy, then the region info and the frames *)
  unbox MUC. unbox WMC. unbox DST1.
  lazymatch goal with H : mem_inv asegs ?mf |- _ => rename mf into m5 end.
  assert (MUF : munch [(bv_unsigned sp - 1024, bv_unsigned sp); (RI, RI + 128);
                       (FAA + 4 * c_num_freed (get_cls st c), FAA + 4 * (c_num_freed (get_cls st c) + Z.of_nat (length ks)))]
                  mE m5).
  { eapply munch_trans; eapply munch_weaken; [| exact MUC | | exact MUG];
      intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; clear - Hx; lia. }
  assert (WMF : wmono asegs mE m5) by (eapply wmono_trans; [exact WMC| exact WMG]).
  eapply KONT. unfold ARecycleS.rta_ret. cbv zeta.
  exists m0, mE.
  split; [rewrite RIE; exact MU0|]. split; [exact WM0|]. split; [exact ENS|].
  split; [rewrite RIE, FAE; unfold ARecycleS.RTA_STK, ARI_STRIDE; exact MUF|].
  split; [exact WMF|]. split; [assumption|]. split; [assumption|].
  split; [|split].
  - (* the region info: num_freed raised, the mutex word back to 0, the freed counter (junk) raised *)
    unfold aregion_cells. cbv zeta. rewrite get_cls_put_cls_eq, GS2, RIE.
    cbn [cls_set_num_freed cls_set_mapped_free_array c_num_freed c_mapped_free_array c_allocated_user c_mapped_user].
    split; [exact RG0|]. split; [exact RGE|].
    split; [exists b64; exact RGJ1|]. split; [exact RG68|].
    replace 56 with (8 + (16 + 32)) by reflexivity.
    apply junk_merge; [exists b72; exact J72| | lia| lia].
    apply junk_merge; [| | lia| lia].
    + replace (RI + 72 + 8) with (RI + 80) by ring. exact (junk_of_cells _ _ _ C80).
    + replace (RI + 72 + 8 + 16) with (RI + 96) by ring. exists b96. exact J96.
  - (* the free array: the old entries, then the n chunks; the tail and the shadow junk up to new *)
    unfold afreearray. cbv zeta. rewrite get_cls_put_cls_eq, GS2, FAE.
    cbn [cls_set_num_freed cls_set_mapped_free_array c_num_freed c_mapped_free_array].
    unfold ARecycleS.x_free_app. cbn [x_cls xc_free]. rewrite Z.eqb_refl. cbn [xc_free].
    split; [|split].
    + rewrite map_app. apply F_agetfrom.u32arr_app.
      * eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact FAUE| exact MUF| exact WMF|]. rewrite length_map, LFR. rta_geo GEO.
      * rewrite length_map, LFR. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ARepFrame.u32arr_frame; [exact DST1| exact MUG| exact WMG|].
        rewrite length_map. rta_geo GEO.
    + replace (FAA + 4 * (c_num_freed (get_cls st c) + Z.of_nat (length ks)))
        with (FAA + 4 * c_num_freed (get_cls st c) + 4 * Z.of_nat (length ks)) by ring.
      eapply junk_frame; [exact JTL| exact MUF| exact WMF|]. intros _. rta_geo GEO.
    + eapply junk_frame; [exact JS| exact MUF| exact WMF|]. intros _. rta_geo GEO.
  - (* EnsureFreeArraySpace's cells: W7's writes are apart from the image and the context *)
    eapply (F_aensure.m3_cells_frame L mE m5 _ M3E MUF WMF).
    repeat (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI, AIMG_LO; clear - GEO D2 CX2; rta_geo_open|]).
    apply Forall_nil.
Qed.

End CANSEC1.
