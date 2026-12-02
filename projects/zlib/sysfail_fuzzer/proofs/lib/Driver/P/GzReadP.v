(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).



Definition GZAVAIL_TICKS_S : Z := 1.     
Definition GZLOOK_TICKS_S : Z := 4.      
Definition GZDECOMP_TICKS_S : Z := 2.    
Definition GZFETCH_TICKS_S : Z := 5.     
Definition GZREAD_TICKS_S : Z := 8.      
Definition GZREADX_TICKS_S : Z := 9.     

Section GzReadP.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
   
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
   
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
   
  Variables f_gz_avail f_gz_look f_gz_decomp f_gz_fetch f_gz_read f_gzread : Z.
  Variables GZAVAIL_DEPTH_S GZLOOK_DEPTH_S GZDECOMP_DEPTH_S GZFETCH_DEPTH_S GZREAD_DEPTH_S GZREADX_DEPTH_S : Z.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  Definition wz (z : Z) : word := Z_to_bv 64 z.
  Definition rep (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    GzStateP.gzrep psegsS gz_defrep gz_infrep m L p g.
   
  Definition in_buf (b n a : Z) : Prop := b <= a < b + n.
  Definition no_buf (_ : Z) : Prop := False.

  

  Definition rdo_contract {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      rep m (bmapS (DState.d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> xpre m (bmapS (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> a < bv_unsigned sp - D \/ bv_unsigned sp <= a) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st
        (fun r st' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
                  (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).

  

  Definition rd_contract {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> Prop) : Prop :=
    rdo_contract D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre xpre W (fun res _ _ m' L' => Q res m' L').

   
  Definition rd_hpost {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option block) -> Prop :=
    fun res m' L' => rep m' L' p (gres res) /\ GzReadM.gz_rhinv (gres res).
   
  Definition buf_pre (p : Z) (g : gzst) (b n : Z) : mem -> (N -> option block) -> word -> Prop :=
    fun m L tp => (exists junk, rw_cells psegsS m b [CB (Z.to_nat n) junk])
      /\ forall a, in_buf b n a -> ~ GzStateP.gzfp L p g a /\ ~ GzCallP.gz_xsys SYS_B sched_fp tp a.
  Definition buf_bytes (b : Z) (bytes : list Z) (m' : mem) : Prop :=
    rw_cells psegsS m' b [CB (length bytes) (map (Z_to_bv 8) bytes)].

   
  Definition gz_avail_stmtP : Prop :=
    forall p g a1 a2,
      rd_contract GZAVAIL_DEPTH_S GZAVAIL_TICKS_S f_gz_avail (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) fst p g a1 a2
        (fun g => GzReadM.gz_rhinv g /\ 0 < gz_size g) (fun _ _ _ => True) no_buf (rd_hpost snd p).

   
  Definition gz_look_stmtP : Prop :=
    forall p g a1 a2,
      rd_contract GZLOOK_DEPTH_S GZLOOK_TICKS_S f_gz_look (fun hk => GzReadFuel.rd_look strerr hk g) fst p g a1 a2
        GzReadM.gz_rinv (fun _ _ _ => True) no_buf (rd_hpost snd p).

  

  Definition gz_decomp_out_stmtP : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rd_contract GZDECOMP_DEPTH_S GZDECOMP_TICKS_S f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g))
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ gz_how g = GZIP)
        (fun m L _ => exists bo oo k, gz_out g = Some (bo, oo) /\ L bo = Some k
           /\ rw_cells psegsS m (p + 160) [C8 (wz (blk_addr k))] /\ rw_cells psegsS m (p + 168) [C4 (wz (2 * gz_size g))])
        no_buf (rd_hpost snd p).

  

  Definition rep_hn (m : mem) (L : N -> option block) (p : Z) (g : gzst) (h nx : Z) : Prop :=
    exists m0, rep m0 L p (gz_set_have 0 g) /\ rw_cells psegsS m p [C4 (wz h)] /\ rw_cells psegsS m (p + 8) [C8 (wz nx)]
      /\ (forall a, ~ (p <= a < p + 4 \/ p + 8 <= a < p + 16) -> m (Mem.wa a) = m0 (Mem.wa a)).
  Definition gz_decomp_user_stmtP : Prop :=
    forall p g a1 a2 b n, 0 < n -> exists f0, forall f, (f0 <= f)%nat ->
      rd_contract GZDECOMP_DEPTH_S GZDECOMP_TICKS_S f_gz_decomp
        (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n)
        (fun r => fst (fst r)) p g a1 a2
        (fun g => GzReadM.gz_rinv g /\ gz_how g = GZIP)
        (fun m L tp => rw_cells psegsS m (p + 160) [C8 (wz b)] /\ rw_cells psegsS m (p + 168) [C4 (wz n)]
           /\ buf_pre p g b n m L tp)
        (in_buf b n)
        (fun r m' L' => let '(_, bytes, g') := r in
           rep_hn m' L' p g' (Z.of_nat (length bytes)) b /\ GzReadM.gz_rhinv (gz_set_have 0 g')
           /\ gz_have g' = Z.of_nat (length bytes) /\ buf_bytes b bytes m').

   
  Definition gz_fetch_stmtP : Prop :=
    forall p g a1 a2, exists f0, forall f, (f0 <= f)%nat ->
      rd_contract GZFETCH_DEPTH_S GZFETCH_TICKS_S f_gz_fetch
        (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
        fst p g a1 a2 GzReadM.gz_rinv (fun _ _ _ => True) no_buf (rd_hpost snd p).

   
  Definition gz_read_stmtP : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 = len -> exists f0, forall f, (f0 <= f)%nat ->
      rd_contract GZREAD_DEPTH_S GZREAD_TICKS_S f_gz_read
        (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => Z.of_nat (length (fst r))) p g a1 a2 GzReadM.gz_rhinv (buf_pre p g b len) (in_buf b len)
        (fun r m' L' => rd_hpost snd p r m' L' /\ buf_bytes b (fst r) m').

  

  Definition gzread_stmtP : Prop :=
    forall p g a1 a2 b len, bv_unsigned a1 = b -> bv_unsigned a2 mod 4294967296 = len -> exists f0, forall f, (f0 <= f)%nat ->
      rd_contract GZREADX_DEPTH_S GZREADX_TICKS_S f_gzread
        (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk
                     f f f len g)
        (fun r => fst (fst r)) p g a1 a2 GzReadM.gz_rhinv (buf_pre p g b len) (in_buf b len)
        (fun r m' L' => let '(_, bytes, g') := r in rd_hpost (fun _ => g') p r m' L' /\ buf_bytes b bytes m').

  

  Definition rdo_contractB {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      rep m (bmapS (DState.d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> xpre m (bmapS (DState.d_blocks d) LBL) tp ->
      (forall a, W a -> (a < bv_unsigned sp - D \/ bv_unsigned sp <= a) /\ a < B) ->
      (forall a, W a -> rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st
        (fun r st' ms' => let '(res, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (LBL' : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz (rv res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8
                           s9 s10 s11 t3' t4' t5' t6')
                      F' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
                  (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ W a) lo m st' d' m' LBL' fc' B
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).
  Definition rd_contractB {A : Type} (D TICKS fentry : Z) (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (a1 a2 : word) (hpre : gzst -> Prop) (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> Prop) : Prop :=
    rdo_contractB D TICKS fentry model rv p g (fun a0 a1' a2' _ => bv_unsigned a0 = p /\ a1' = a1 /\ a2' = a2)
      hpre xpre W (fun res _ _ m' L' => Q res m' L').
End GzReadP.
