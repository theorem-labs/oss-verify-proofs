(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ARecycleS to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ASF_kit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr RunConst ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require Import AImg AProto ABase ARep ARepQ AHeapP ASec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require F_aensure AFpKeep AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrlSt.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section ARecycleS.
Context {rc : runConstT}.

 
 
 

Definition A_MERGE : Z := AddrA.f__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE12MergeBatchesEPS3_.
 
Definition MERGE_STK : Z := 16.



Fixpoint merge_bq (cur : abatch * qbatchc) (rest : list (abatch * qbatchc)) {struct rest}
    : list (abatch * qbatchc) * list (abatch * qbatchc) * Z :=
  match rest with
  | [] => ([cur], [], 0)
  | nx :: rest' =>
      if b_count (fst cur) + b_count (fst nx) <=? Q_BATCH then
        let cur' := (mkABatch (b_count (fst cur) + b_count (fst nx))
                              (b_size (fst cur) + (b_size (fst nx) - Q_BATCH_BYTES))
                              (b_chunks (fst nx) ++ b_chunks (fst cur)),
                     mkQB (qb_slot (snd cur)) (qb_ks (snd nx) ++ qb_ks (snd cur))) in
        let '(l, ex, exb) := merge_bq cur' rest' in
        (l, (mkABatch 0 Q_BATCH_BYTES [], mkQB (qb_slot (snd nx)) []) :: ex, exb + Q_BATCH_BYTES)
      else
        let '(l, ex, exb) := merge_bq nx rest' in
        (cur :: l, ex, exb)
  end.

 
Lemma merge_bq_fst : forall rest cur,
  let '(l, ex, exb) := merge_bq cur rest in
  merge_batches (fst cur) (map fst rest) = (map fst l, map fst ex, exb).
Proof.
  induction rest as [|nx rest IH]; intros cur; cbn [merge_bq merge_batches map].
  - reflexivity.
  - destruct (_ <=? _) eqn:E.
    + match goal with |- context [merge_bq ?c rest] => specialize (IH c) end.
      destruct (merge_bq _ rest) as [[l ex] exb]. cbn [fst] in IH |- *. rewrite IH. reflexivity.
    + specialize (IH nx). destruct (merge_bq nx rest) as [[l ex] exb]. rewrite IH. reflexivity.
Qed.



Definition merge_post (L : alayout) (T : Z) (bs : list abatch) (qs : list qbatchc) (bytes : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (lo : Z) (m : amem)
    : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (m' : amem) (gl ex : list (abatch * qbatchc)) (exb : Z),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ (match combine bs qs with [] => gl = [] /\ ex = [] /\ exb = 0
                                 | c :: rest => merge_bq c rest = (gl, ex, exb) end)
    /\ munch ((bv_unsigned sp - MERGE_STK, bv_unsigned sp) :: (AQ_GCACHE, AQ_GCACHE + 32) :: (T, T + 32)
              :: map (fun q => (abatch_addr L (qb_slot q), abatch_addr L (qb_slot q) + Q_BATCH_BYTES)) qs) m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
    /\ aqcache L m' AQ_GCACHE (map fst gl) (map snd gl) (bytes - exb)
    /\ aqcache L m' T (map fst ex) (map snd ex) exb.



Definition merge_stmtA : Prop :=
  forall (L : alayout) (RNG : footprint) (bs : list abatch) (qs : list qbatchc) (bytes T lo : Z) (m : amem)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
    ATOP <= lo ->
    Forall (fun q => AIMG_HI <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= ATOP) qs ->
    batches_bytes bs < 2^63 ->
    aqcache L m AQ_GCACHE bs qs bytes ->
    Forall (fun b => Q_BATCH_BYTES <= b_size b) bs -> List.NoDup (map qb_slot qs) -> Forall (fun q => 0 <= qb_slot q) qs ->
    rw_cells asegs m T [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
    bv_unsigned sp <= T ->
    mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - MERGE_STK ->
    a0 = Z_to_bv 64 AQ_GCACHE -> a1 = Z_to_bv 64 T ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AQ_GCACHE 32 -> rng RNG T 32 ->
    Forall (fun q => rng RNG (abatch_addr L (qb_slot q)) Q_BATCH_BYTES) qs ->
    evtF asegs RNG (merge_post L T bs qs bytes ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_MERGE) fc None m (seg_rom asegs)).

 
 
 

 
Definition x_free_app (X : aconc) (c : Z) (ks : list Z) : aconc :=
  mkAConc (fun c' => if c' =? c then mkXClass (xc_free (x_cls X c) ++ ks) (xc_cache (x_cls X c)) else x_cls X c')
          (x_busy X).

 
Definition x_cache_set (X : aconc) (c : Z) (l : list Z) : aconc :=
  mkAConc (fun c' => if c' =? c then mkXClass (xc_free (x_cls X c)) l else x_cls X c') (x_busy X).

 
 
 

Definition A_RTA : Z :=
  AddrA.f__ZN11__sanitizer20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEE17ReturnToAllocatorEPNS_12MemoryMapperIS5_EEPNS_14AllocatorStatsEmPKjm.
 
Definition RTA_STK : Z := 1024.



Definition rta_ret (L : alayout) (RNG : footprint) (sp : word) (st : astate) (X : aconc) (c : Z) (ks : list Z)
    (lo : Z) (sj : list word) (m : amem) (st2 : astate) (RNG' : footprint) (m' : amem) : Prop :=
  let n := Z.of_nat (length ks) in
  let r := get_cls st c in
  let st2' := put_cls c (cls_set_num_freed (c_num_freed r + n) (get_cls st2 c)) st2 in
  

  exists m0 mE,
     munch [(bv_unsigned sp - 128, bv_unsigned sp); (aregion_info L c, aregion_info L c + 8)] m m0
  /\ wmono asegs m m0
  /\ F_aensure.ensure_ret L RNG (Z_to_bv 64 (bv_unsigned sp - 128)) st c (c_num_freed r + n) lo sj m0 st2 RNG' mE
  /\ munch [(bv_unsigned sp - RTA_STK, bv_unsigned sp); (aregion_info L c, aregion_info L c + ARI_STRIDE);
            (afreearr L c + 4 * c_num_freed r, afreearr L c + 4 * (c_num_freed r + n))] mE m'
  /\ wmono asegs mE m' /\ mem_inv asegs m' /\ stk asegs m' lo (bv_unsigned sp)
  /\ aregion_cells L st2' m' c /\ afreearray L st2' (x_free_app X c ks) m' c
  /\ F_aensure.m3_cells L m'.



Definition rta_stmtA : Prop :=
  forall RNG {R} (k : astate -> bool -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate) (X : aconc) (c lo CH : Z) (ks : list Z)
    (sj : list word),
    let r := get_cls st c in let n := Z.of_nat (length ks) in let mfa := c_mapped_free_array r in
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RTA_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 AINSTANCE -> a3 = Z_to_bv 64 c -> a4 = Z_to_bv 64 CH -> a5 = Z_to_bv 64 n -> 0 < n ->
    F_aensure.m3_cells L m -> aregion_cells L st m c -> afreearray L st X m c ->
    Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed r ->
    u32arr asegs m CH (map (fun k0 => Z_to_bv 64 (acompact c k0)) ks) ->
    (CH + 4 * n <= afreearr L c \/ afreearr L c + K_FREEARR_MAX <= CH) ->
    (CH + 4 * n <= aregion_info L c \/ aregion_info L c + ARI_STRIDE <= CH) ->
    (CH + 4 * n <= bv_unsigned sp - RTA_STK \/ bv_unsigned sp <= CH) ->
    (CH + 4 * n <= al_t L + 2800 \/ al_t L + 3168 <= CH) ->
    (CH + 4 * n <= shad (afreearr L c) \/ shad (afreearr L c) + shlen K_FREEARR_MAX <= CH) ->
    u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
    azero m (shad (afreearr L c + mfa)) (shlen (K_FREEARR_MAX - mfa)) ->
    a_space_beg st = al_space_beg L -> 1 <= c < K_NUM_CLASSES ->
    0 <= mfa <= K_FREEARR_MAX -> mfa mod K_FREEARR_MAP = 0 -> 4 * (c_num_freed r + n) <= K_FREEARR_MAX ->
    4 * c_num_freed r <= mfa ->
    0x10007fff8000 <= al_space_beg L -> al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP ->
    al_space_beg L mod K_ALIGN = 0 ->
    sclr (al_ctx L) 65536 -> al_ctx L + 4096 <= ATOP -> sclr (al_t L) 4096 -> al_t L + 4096 <= ATOP ->
    (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L) ->
    (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L) ->
    (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L) ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (al_ctx L) 4096 -> rng RNG (al_t L) 4096 ->
    rng RNG (aregion_info L c) ARI_STRIDE -> rng RNG (afreearr L c) mfa -> rng RNG CH (4 * n) ->
    AIMG_HI <= al_ctx L -> iclr (al_t L) 4096 ->
    (forall st2 RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        rta_ret L RNG sp st X c ks lo sj m st2 RNG' m' ->
        implS asegs RNG' (aembed ATOP (k st2 true)) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (ensure_free_array st c (c_num_freed r + n) k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_RTA) fc None m (seg_rom asegs)).

 
 
 

Definition A_LCDEALLOC : Z :=
  AddrA.f__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE10DeallocateEPS6_mPv.
 
Definition LCD_STK : Z := 48 + 64 + RTA_STK.



Definition lcd_ret (L : alayout) (st : astate) (X : aconc) (c ki : Z) (m : amem) (st' : astate) (X' : aconc)
    (m' : amem) : Prop :=
  let xc := xc_cache (x_cls X c) in
  let cnt := c_count (get_cls st c) in let mc := max_count st c in
     ((cnt < mc /\ X' = x_cache_set X c (xc ++ [ki]))
      \/ (cnt = mc /\ X' = x_cache_set (x_free_app X c (skipn (Z.to_nat (cnt - mc / 2)) xc)) c
                                      (firstn (Z.to_nat (cnt - mc / 2)) xc ++ [ki])))
  /\ acache_cells L st' X' m' c /\ aregion_cells L st' m' c /\ afreearray L st' X' m' c.



Definition lcd_pre (RNG : footprint) (L : alayout) (st : astate) (X : aconc) (c : Z) (sj : list word) (m : amem)
    : Prop :=
  let r := get_cls st c in let mfa := c_mapped_free_array r in
     a_cinit st = true /\ 1 <= c < K_NUM_CLASSES
  /\ acache_cells L st X m c /\ Z.of_nat (length (xc_cache (x_cls X c))) = c_count r
  /\ 0 < max_count st c /\ c_count r <= max_count st c
  /\ (exists stj, rw_cells asegs m (acache_addr L 0 + 2576) [C8 stj])
  /\ F_aensure.m3_cells L m /\ aregion_cells L st m c /\ afreearray L st X m c
  /\ Z.of_nat (length (xc_free (x_cls X c))) = c_num_freed r
  /\ u64arr asegs m (al_t L + 2800) sj /\ length sj = 46%nat
  /\ azero m (shad (afreearr L c + mfa)) (shlen (K_FREEARR_MAX - mfa))
  /\ a_space_beg st = al_space_beg L
  /\ 0 <= mfa <= K_FREEARR_MAX /\ 4 * c_num_freed r <= mfa
  /\ mfa mod K_FREEARR_MAP = 0 /\ 4 * (c_num_freed r + max_count st c / 2) <= K_FREEARR_MAX
  /\ 0x10007fff8000 <= al_space_beg L /\ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= ATOP
  /\ al_space_beg L mod K_ALIGN = 0
  /\ sclr (al_ctx L) 65536 /\ al_ctx L + 4096 <= ATOP /\ sclr (al_t L) 4096 /\ al_t L + 4096 <= ATOP
  /\ (al_ctx L + 4096 <= al_t L \/ al_t L + 4096 <= al_ctx L)
  /\ (al_ctx L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_ctx L)
  /\ (al_t L + 4096 <= al_space_beg L \/ al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA <= al_t L)
  /\ rng_aimg RNG /\ rng RNG (al_ctx L) 4096 /\ rng RNG (al_t L) 4096
  /\ rng RNG (aregion_info L c) ARI_STRIDE /\ rng RNG (afreearr L c) mfa
  /\ AIMG_HI <= al_ctx L /\ iclr (al_t L) 4096
   
  /\ al_t L mod 4096 = 0.

 
Definition lcd_W (L : alayout) (c : Z) (sp : word) (STK : Z) : list (Z * Z) :=
  [(bv_unsigned sp - STK, bv_unsigned sp); (acache_addr L c, acache_addr L c + 80);
   (acache_addr L 0 + 2576, acache_addr L 0 + 2584); (aregion_info L c, aregion_info L c + ARI_STRIDE);
   (afreearr L c, afreearr L c + K_FREEARR_MAX);
   (shad (afreearr L c), shad (afreearr L c) + shlen K_FREEARR_MAX); (al_t L + 2800, al_t L + 3168)].



Definition lcd_retB (L : alayout) (RNG' : footprint) (st st' : astate) (c : Z) (m' : amem) : Prop :=
  let mfa := c_mapped_free_array (get_cls st c) in let mfa' := c_mapped_free_array (get_cls st' c) in
     (mfa' = mfa
      \/ (rng RNG' (afreearr L c + mfa) (mfa' - mfa) /\ rng RNG' (shad (afreearr L c + mfa)) (shlen (mfa' - mfa))
          /\ fp_bw RNG'))
  /\ azero m' (shad (afreearr L c + mfa')) (shlen (K_FREEARR_MAX - mfa'))
  /\ (exists sj', u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat).



Definition lcd_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate) (X : aconc) (c ki lo : Z) (sj : list word),
    

    (ki + 1) * size_of_class c <= K_FREEARR_OFF ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - LCD_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 (acache_addr L 0) -> a1 = Z_to_bv 64 AINSTANCE -> a2 = Z_to_bv 64 c ->
    a3 = Z_to_bv 64 (aslot_addr L c ki) -> 0 <= ki < ndist st c ->
    lcd_pre RNG L st X c sj m -> rng RNG lo (bv_unsigned sp - lo) ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ITreeAU2.fp_le RNG RNG' -> st' = AsanCtrlSt.cache_dealloc_st st c -> lcd_ret L st X c ki m st' X' m' ->
        lcd_retB L RNG' st st' c m' ->
        munch (lcd_W L c sp LCD_STK) m m' ->
        wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) -> F_aensure.m3_cells L m' ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (cache_dealloc st c k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_LCDEALLOC) fc None m (seg_rom asegs)).

 
 
 

Definition A_QCRECYCLE : Z := AddrA.f__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE.
 
Definition QCR_STK : Z := 48 + LCD_STK.

 
Definition x_busy_set (X : aconc) (l : list xbusy) : aconc := mkAConc (x_cls X) l.

 
Definition xrec (X : aconc) (R : list (Z * Z)) (X' : aconc) : Prop :=
  forall b, In b (x_busy X') <-> In b (x_busy X) /\ ~ In (xb_class b, xb_slot b) R.



Definition qcrp_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate) (X : aconc) (b : xbusy) (rest : list xbusy)
    (CBO lo : Z) (sj : list word),
    let c := xb_class b in let kk := xb_slot b in let S := size_of_class c in
    

    bv_unsigned sp <= CBO -> rng RNG CBO 8 ->
    (kk + 1) * S <= c_mapped_user (get_cls st c) -> c_mapped_user (get_cls st c) <= K_FREEARR_OFF ->
    0 < xb_n b < 2^32 ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - QCR_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (xb_hdr L b) ->
    rw_cells asegs m CBO [C8 (Z_to_bv 64 (acache_addr L 0))] ->
    xb_st b = BQuar -> Permutation.Permutation (x_busy X) (b :: rest) -> 0 <= kk < ndist st c ->
    aslot_busy L m b ->
    rw_cells asegs m (shad (aslot_addr L c kk)) [CB (Z.to_nat (shlen S)) (slot_shadow_bytes S (Some b))] ->
    ainstance L st m ->
    lcd_pre RNG L st X c sj m -> rng RNG lo (bv_unsigned sp - lo) ->
    rng RNG (aslot_addr L c kk) S -> rng RNG (shad (aslot_addr L c kk)) (shlen S) ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        ITreeAU2.fp_le RNG RNG' -> st' = AsanCtrlSt.cache_dealloc_st st c ->
        lcd_ret L st (x_busy_set X rest) c kk m st' X' m' ->
        lcd_retB L RNG' st st' c m' ->
        junk_at m' (aslot_addr L c kk) S ->
        rw_cells asegs m' (shad (aslot_addr L c kk)) [CB (Z.to_nat (shlen S)) (slot_shadow_bytes S None)] ->
        munch ((aslot_addr L c kk, aslot_addr L c kk + S)
               :: (shad (aslot_addr L c kk), shad (aslot_addr L c kk) + shlen S) :: lcd_W L c sp QCR_STK) m m' ->
        wmono asegs m m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) -> F_aensure.m3_cells L m' ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st (CPrim c (xb_n b)) k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).

 
 
 



Definition hq_off (H : aholes) : aholes := mkAHoles (fun _ _ _ _ => True) (ah_sec H) (ah_depot H) (ah_fake H).



Definition hqs_off (H : aholes) : aholes :=
  mkAHoles (fun _ _ _ _ => True) (fun _ _ _ _ => True) (ah_depot H) (ah_fake H).



Definition qplus (st : astate) (bs : list abatch) : astate :=
  set_qglob (a_qglob st ++ bs) (a_qglob_bytes st + batches_bytes bs) st.



Definition rbatches_ok (X : aconc) (bs : list abatch) (qs : list qbatchc) : Prop :=
     Forall (qentry_ok X) (qentries bs qs)
  /\ List.NoDup (map qb_slot qs) /\ Forall (fun q => 0 <= qb_slot q) qs
  /\ Forall (fun q => exists b, In b (x_busy X) /\ xb_st b = BBatch /\ xb_class b = K_BATCH_CLASS
                                /\ xb_slot b = qb_slot q) qs.

 
Definition aquar_glob_constR (m : amem) : Prop :=
     rw_cells asegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX); C8 (Z_to_bv 64 Q_MIN); C8 (Z_to_bv 64 Q_CACHE)]
  /\ rw_cells asegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)].



Definition qnumR (st : astate) : Prop :=
     a_qloc_bytes st = batches_bytes (a_qloc st) /\ a_qglob_bytes st = batches_bytes (a_qglob st)
  /\ Forall (fun b => Q_BATCH_BYTES <= b_size b) (a_qloc st ++ a_qglob st)
  /\ a_qloc_bytes st <= Q_CACHE /\ a_qglob_bytes st <= 2 * Q_MAX + Q_CACHE + Q_BATCH_BYTES.

 
Definition AQUARr_at (L : alayout) (st : astate) (X : aconc) (Q : qconc) (m : amem) : Prop :=
     aquar_glob_constR m
  /\ aqcache L m (aq_tcache L) (a_qloc st) (q_loc Q) (a_qloc_bytes st)
  /\ aqcache L m AQ_GCACHE (a_qglob st) (q_glob Q) (a_qglob_bytes st)
  /\ aintal (q_ia Q) m
  /\ qcoupled L st X Q
  /\ qnumR st.

 
 
 

 
Definition sec_W (ch : achunk) : list (Z * Z) :=
  match ch with CSec mb ms _ => [(mb, mb + ms); (shad mb, shad mb + shlen ms)] | CPrim _ _ => [] end.



Definition sec_hdr_W (cs : list achunk) : list (Z * Z) :=
  flat_map (fun ch => match ch with CSec mb _ _ => [(mb, mb + 32)] | CPrim _ _ => [] end) cs.

 
Definition slots_W (L : alayout) (ks : list (Z * Z)) : list (Z * Z) :=
  flat_map (fun ck => [(aslot_addr L (fst ck) (snd ck), aslot_addr L (fst ck) (snd ck) + size_of_class (fst ck));
                       (shad (aslot_addr L (fst ck) (snd ck)),
                        shad (aslot_addr L (fst ck) (snd ck)) + shlen (size_of_class (fst ck)))]) ks.

 
Definition farr_W (L : alayout) : list (Z * Z) :=
  flat_map (fun c => [(afreearr L c, afreearr L c + K_FREEARR_MAX);
                      (shad (afreearr L c), shad (afreearr L c) + shlen K_FREEARR_MAX)])
           (map Z.of_nat (List.seq 1 (Z.to_nat (K_NUM_CLASSES - 1)))).



Definition recy_W (L : alayout) (st : astate) (bs : list abatch) (qs : list qbatchc) (sp : word) (STK : Z)
    : list (Z * Z) :=
  [(bv_unsigned sp - STK, bv_unsigned sp); (al_t L + 208, al_t L + 3168); (AINSTANCE, AINSTANCE + 728);
   (al_space_beg L + K_SPACE_SIZE, al_space_beg L + K_SPACE_SIZE + K_SPACE_EXTRA);
   (al_ptr_array L, al_ptr_array L + 8 * a_nres st)]
  ++ farr_W L ++ slots_W L (qprim_ids (qentries bs qs))
  ++ map (fun q => (abatch_addr L (qb_slot q), abatch_addr L (qb_slot q) + Q_BATCH_BYTES)) qs
  ++ flat_map sec_W (flat_map b_chunks bs) ++ sec_hdr_W (achunks st ++ flat_map b_chunks bs).



Definition lda_W (L : alayout) (st : astate) (order : list achunk) (mb ms S : Z) (sp : word) (STK : Z)
    : list (Z * Z) :=
  [(bv_unsigned sp - STK, bv_unsigned sp); (AINSTANCE, AINSTANCE + 728); (S + 16, S + 32);
   (al_ptr_array L, al_ptr_array L + 8 * a_nres st); (al_t L + 2800, al_t L + 3168);
   (mb, mb + ms); (shad mb, shad mb + shlen ms)] ++ sec_hdr_W order.

 
 
 

Definition A_DORECYCLE : Z :=
  AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE9DoRecycleEPNS_15QuarantineCacheIS2_EES2_.


Definition DORC_STK : Z := 112 + 4096.



Definition adepot_mframe (H : aholes) : Prop :=
  forall L m m' W,
    ah_depot H L m -> munch W m m' ->
    Forall (fun iv => forall a, fst iv <= a < snd iv ->
                         ~ (AddrA.d__ZN11__sanitizerL10stackStoreE <= a < AddrA.d__ZZN11__sanitizer17StackTracePrinter9GetOrInitEvE18stacktrace_printer) /\ ~ (al_nodes L <= a < al_nodes L + 1048576)
                         /\ ~ (al_store L <= a < al_store L + 8388608)) W ->
    ah_depot H L m'.



Definition dorec_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc)
    (bs : list abatch) (qs : list qbatchc) (T bytes lo : Z),
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - DORC_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a1 = Z_to_bv 64 T -> a2 = Z_to_bv 64 (acache_addr L 0) ->
     
    (forall L0 st0 X0 m0, ah_sec H L0 st0 X0 m0 <-> ASEC_of L0 st0 X0 m0) ->
    AREP (hqs_off H) L st X m -> ASEC_of L (qplus st bs) X m ->
    aqcache L m T bs qs bytes -> bytes = batches_bytes bs -> rbatches_ok X bs qs ->
    List.NoDup (qprim_ids (qentries bs qs)) ->
    Forall (fun q => T + 32 <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + Q_BATCH_BYTES <= T) qs ->
    (T + 32 <= bv_unsigned sp - DORC_STK \/ bv_unsigned sp <= T) -> ATOP <= T ->
    rng RNG lo (bv_unsigned sp - lo) ->
    arng L RNG (qplus st bs) -> a_cinit st = true -> ahole_laws H -> adepot_mframe H ->
    rng RNG T 32 ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG' -> st' = AsanCtrlSt.do_recycle_st st bs ->
        xrec X (qprim_ids (qentries bs qs) ++ map (fun q => (K_BATCH_CLASS, qb_slot q)) qs) X' ->
        AREP (hq_off H) L st' X' m' ->
        arng L RNG' st' ->
        rw_cells asegs m' T [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] ->
        munch ((T, T + 32) :: recy_W L st bs qs sp DORC_STK) m m' ->
        mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (do_recycle st bs k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_DORECYCLE) fc None m (seg_rom asegs)).

 
 
 

Definition A_RECYCLE : Z :=
  AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE7RecycleEmS2_.
 
Definition REC_STK : Z := 128 + DORC_STK.



Definition rec_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (H : aholes) (L : alayout) (st : astate) (X : aconc) (Qc : qconc)
    (lo : Z),
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - REC_STK ->
    mem_inv asegs m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 Q_MIN -> a2 = Z_to_bv 64 (acache_addr L 0) ->
    AREP (hq_off H) L st X m -> AQUARr_at L st X Qc m ->
     
    (forall L0 st0 X0 m0, ah_quar H L0 st0 X0 m0 <-> AQUAR L0 st0 X0 m0) ->
     
    (forall L0 st0 X0 m0, ah_sec H L0 st0 X0 m0 <-> ASEC_of L0 st0 X0 m0) ->
    rng RNG lo (bv_unsigned sp - lo) ->
    

    arng L RNG st -> a_cinit st = true -> ahole_laws H -> adepot_mframe H ->
    rng RNG AQUAR_Q 0xc0 ->
    (forall st' X' RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpZone.fpk L RNG RNG' -> st' = AsanCtrlSt.recycle_st st Q_MIN ->
         
        (exists R, xrec X R X' /\ Forall (fun ck => exists b, In b (x_busy X) /\ (xb_class b, xb_slot b) = ck
                                              /\ (xb_st b = BQuar \/ xb_st b = BBatch)) R) ->
        AREP H L st' X' m' ->
        arng L RNG' st' ->
        munch ((AQUAR_Q, AQUAR_Q + 0xc0) :: recy_W L st (a_qglob st) (q_glob Qc) sp REC_STK) m m' ->
        mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle st Q_MIN k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_RECYCLE) fc None m (seg_rom asegs)).

 
 
 

Definition A_DRAIN : Z :=
  AddrA.f__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_.



Definition drain_r {R} (st : astate) (k : astate -> AM R) : AM R :=
  let st1 := set_qglob (a_qglob st ++ a_qloc st) (a_qglob_bytes st + a_qloc_bytes st) (set_qloc [] 0 st) in
  if Q_MAX <? a_qglob_bytes st1 then recycle st1 Q_MIN k else k st1.




 
 
 

Definition A_LDEALLOC : Z :=
  AddrA.f__ZN11__sanitizer18LargeMmapAllocatorIN6__asan20AsanMapUnmapCallbackENS_33LargeMmapAllocatorPtrArrayDynamicENS_21LocalAddressSpaceViewEE10DeallocateEPNS_14AllocatorStatsEPv.


Definition LDA_STK : Z := 2048.



Definition asec_chunk_rc (m : amem) (ch : achunk) (idx : Z) : Prop :=
  match ch with
  | CSec mb ms n =>
       rw_cells asegs m mb [C8 (Z_to_bv 64 mb); C8 (Z_to_bv 64 ms); C8 (Z_to_bv 64 (needed_size n)); C8 (Z_to_bv 64 idx)]
    /\ junk_at m (mb + 32) (ms - 32)
    /\ wr_at asegs m (shad mb) (shlen ms)
  | CPrim _ _ => False
  end.

 
Definition asec_arr_rc (L : alayout) (st : astate) (cs : list achunk) (order : list achunk) (i : nat) (m : amem)
    : Prop :=
     Permutation.Permutation order cs
  /\ u64arr asegs m (al_ptr_array L) (map (fun ch => Z_to_bv 64 (sec_mb ch)) order)
  /\ junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st))
  /\ (forall j ch, nth_error order j = Some ch ->
        if Nat.eqb j i then asec_chunk_rc m ch (Z.of_nat j)
        else exists lv : bool, (lv = true <-> sec_live st ch) /\ asec_chunk m ch (Z.of_nat j) lv).



Definition lda_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate)
    (cs order : list achunk) (i : nat) (mb ms n S lo : Z) (sj : list word),
    let ch := CSec mb ms n in
    S = AINSTANCE + 688 ->
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - LDA_STK ->
    mem_inv asegs m -> arelro m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 (AINSTANCE + 64) -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (mb + 4096) ->
    nth_error order i = Some ch ->
    asec_wf L st cs -> asec_arr_rc L st cs order i m -> asec_inst L m -> aprim0 L m -> ashz L cs m ->
    ainstance L st m ->
    (exists s16 s24, rw_cells asegs m (S + 16) [C8 s16; C8 s24]) ->
    (S + 32 <= mb \/ mb + ms <= S + 16) ->
    F_aensure.m3_cells L m -> u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG mb ms -> rng RNG (shad mb) (shlen ms) ->
    rng RNG (al_ptr_array L) (8 * a_nres st) -> rng RNG (S + 16) 16 -> rng RNG (al_t L) 4096 ->
    rng RNG (al_ctx L) 4096 -> RSEC cs RNG ->
    (forall st' (cs' : list achunk) RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' -> st' = set_nsec (a_nsec st - 1) st ->
         
        Permutation.Permutation cs (ch :: cs') ->
        asec_wf L st' cs' -> asec_arr L st' cs' m' -> asec_inst L m' -> aprim0 L m' -> ashz L cs' m' ->
        munch (lda_W L st order mb ms S sp LDA_STK) m m' ->
        ainstance L st' m' -> (exists sj', u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat) ->
        F_aensure.m3_cells L m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (large_dealloc st mb ms k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_LDEALLOC) fc None m (seg_rom asegs)).

 
 
 



Definition qcrs_stmtA : Prop :=
  forall RNG {R} (k : astate -> AM R) (Q : R -> footprint -> machine_state -> Prop)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : amem) (L : alayout) (st : astate)
    (cs order : list achunk) (i : nat) (mb ms n CBO lo : Z) (sj : list word),
    let ch := CSec mb ms n in
    stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - (48 + LDA_STK) ->
    mem_inv asegs m -> arelro m -> tp = Z_to_bv 64 ATP ->
    a0 = Z_to_bv 64 CBO -> a1 = Z_to_bv 64 (mb + SEC_UOFF - 16) ->
    (exists cw, rw_cells asegs m CBO [C8 cw]) ->
    nth_error order i = Some ch -> ~ sec_live st ch ->
    asec_wf L st cs -> Permutation.Permutation order cs ->
    u64arr asegs m (al_ptr_array L) (map (fun c0 => Z_to_bv 64 (sec_mb c0)) order) ->
    junk_at m (al_ptr_array L + 8 * a_nsec st) (8 * (a_nres st - a_nsec st)) ->
    (forall j c0, nth_error order j = Some c0 ->
       exists lv : bool, (lv = true <-> sec_live st c0) /\ asec_chunk m c0 (Z.of_nat j) lv) ->
    asec_inst L m -> aprim0 L m -> ashz L cs m -> ainstance L st m ->
    (exists s16 s24, rw_cells asegs m (AINSTANCE + 688 + 16) [C8 s16; C8 s24]) ->
    F_aensure.m3_cells L m -> u64arr asegs m (al_t L + 2800) sj -> length sj = 46%nat ->
    rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG mb ms -> rng RNG (shad mb) (shlen ms) ->
    rng RNG (al_ptr_array L) (8 * a_nres st) -> rng RNG (AINSTANCE + 688 + 16) 16 -> rng RNG (al_t L) 4096 ->
    rng RNG (al_ctx L) 4096 -> RSEC cs RNG ->
    (forall st' (cs' : list achunk) RNG' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6',
        AFpKeep.fp_keep [(shad mb, shad mb + shlen ms)] RNG RNG' -> st' = set_nsec (a_nsec st - 1) st ->
        Permutation.Permutation cs (ch :: cs') ->
        asec_wf L st' cs' -> asec_arr L st' cs' m' -> asec_inst L m' -> aprim0 L m' -> ashz L cs' m' ->
        munch (lda_W L st order mb ms (AINSTANCE + 688) sp (48 + LDA_STK)) m m' ->
        ainstance L st' m' -> (exists sj', u64arr asegs m' (al_t L + 2800) sj' /\ length sj' = 46%nat) ->
        F_aensure.m3_cells L m' -> mem_inv asegs m' -> stk asegs m' lo (bv_unsigned sp) ->
        implS asegs RNG' (aembed ATOP (k st')) (epostF Q)
              (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom asegs))) ->
    implS asegs RNG (aembed ATOP (recycle_chunk st ch k)) (epostF Q)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 A_QCRECYCLE) fc None m (seg_rom asegs)).

End ARecycleS.
