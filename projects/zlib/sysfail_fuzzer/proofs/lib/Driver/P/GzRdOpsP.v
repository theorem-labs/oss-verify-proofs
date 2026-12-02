(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState GzRdSFuel.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzCallP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzRdDinvS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzOpenS.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
 
Definition GZGETC_TICKS_S : Z := GzReadP.GZREAD_TICKS_S.
 
Definition GZFREAD_TICKS_S : Z := GzReadP.GZREAD_TICKS_S.


Definition GZUNGETC_TICKS_S : Z := GzReadP.GZLOOK_TICKS_S + GzReadP.GZFETCH_TICKS_S + 1.


Definition GZGETC_TICKS_W : Z := 26.
Lemma GZGETC_TICKS_W_ok :
  GzRdDinvS.GZGETC_RUN_TICKS + Z.max GzReadPW2.GZREAD_TICKS_W GzOpenS.GZERROR_TICKS <= GZGETC_TICKS_W.
Proof. vm_compute. discriminate. Qed.
Definition GZFREAD_TICKS_W : Z := 26.
Lemma GZFREAD_TICKS_W_ok :
  GzRdDinvS.GZFREAD_RUN_TICKS + Z.max GzReadPW2.GZREAD_TICKS_W GzOpenS.GZERROR_TICKS <= GZFREAD_TICKS_W.
Proof. vm_compute. discriminate. Qed.
Definition GZUNGETC_TICKS_W : Z := 21.
Lemma GZUNGETC_TICKS_W_ok :
  GzRdDinvS.GZUNGETC_RUN_TICKS + Z.max GzReadP.GZLOOK_TICKS_S (Z.max GzReadPW2.GZFETCH_TICKS_W GzOpenS.GZERROR_TICKS)
    <= GZUNGETC_TICKS_W.
Proof. vm_compute. discriminate. Qed.

 
Definition fread_len (size nitems : Z) : Z :=
  if (size =? 0) || (size * nitems <? 2 ^ 64) then size * nitems else 0.

Section GzRdOpsP.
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
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm
                       -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  

  Variables f_gzgetc f_gzfread f_gzungetc : Z.
  Variables GZGETC_DEPTH_S GZFREAD_DEPTH_S GZUNGETC_DEPTH_S : Z.
   
  Variable rclientS : list block -> Z -> Z -> Prop.

  #[local] Abbreviation strerr := StrError.strerror_m.
  #[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
  #[local] Abbreviation REP := (GzReadP.rep psegsS gz_defrep gz_infrep).
  #[local] Abbreviation wz := GzReadP.wz.

   
  #[local] Abbreviation rdo_contract :=
    (GzReadP.rdo_contract (rc:=rc) psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS
       gz_defrep gz_infrep).

   
  Definition rdo_hpost {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option block) -> mem
      -> (N -> option block) -> Prop :=
    fun res _ _ m' L' => REP m' L' p (gres res) /\ GzReadM.gz_rhinv (gres res).
   
  Definition rdo_nrpost {A : Type} (r0 : A) (gres : A -> gzst) (p : Z) (g : gzst) : A -> mem -> (N -> option block)
      -> mem -> (N -> option block) -> Prop :=
    fun res m L m' L' => res = r0 /\ gres res = g /\ REP m' L' p g
      /\ (GzCallP.gz_whinv psegsS m L p g -> GzCallP.gz_whinv psegsS m' L' p g).
  Definition no_args3 (p : Z) (a0 _ _ _ : word) : Prop := bv_unsigned a0 = p.
   
  Definition no_args3r (p : Z) (a0 _ _ _ : word) : Prop := bv_unsigned a0 = p /\ 0 < p.

   
  Definition gzgetc_stmtP : Prop :=
    forall p g, exists f0, forall f, (f0 <= f)%nat ->
      rdo_contract GZGETC_DEPTH_S GZGETC_TICKS_S f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f g) fst p g
        (no_args3r p) GzReadM.gz_rhinv (fun _ _ _ => True) GzReadP.no_buf (rdo_hpost snd p).

  

  Definition gzfread_stmtP : Prop :=
    forall p g b size nitems, exists f0, forall f, (f0 <= f)%nat ->
      rdo_contract GZFREAD_DEPTH_S GZFREAD_TICKS_S f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p
           /\ 0 < p)
        GzReadM.gz_rhinv (GzReadP.buf_pre psegsS SYS_B sched_fp p g b (fread_len size nitems))
        (GzReadP.in_buf b (fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           REP m' L' p g' /\ GzReadM.gz_rhinv g' /\ GzReadP.buf_bytes psegsS b bytes m').

   
  Definition gzungetc_stmtP : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 -> exists f0, forall f, (f0 <= f)%nat ->
      rdo_contract GZUNGETC_DEPTH_S GZUNGETC_TICKS_S f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p /\ 0 < p)
        GzReadM.gz_rhinv (fun _ _ _ => True) GzReadP.no_buf (rdo_hpost snd p).

   
   
  Definition rdo_hpostW {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option block) -> mem
      -> (N -> option block) -> Prop :=
    fun res _ _ m' L' => REP m' L' p (gres res) /\ GzReadRun.gz_rdW (gres res).

  Definition gzfread_stmtW : Prop :=
    forall p g b size nitems, exists f0, forall f, (f0 <= f)%nat ->
      rdo_contract GZFREAD_DEPTH_S GZFREAD_TICKS_W f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p
           /\ 0 < p)
        GzReadRun.gz_rdW (GzReadP.buf_pre psegsS SYS_B sched_fp p g b (fread_len size nitems))
        (GzReadP.in_buf b (fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           REP m' L' p g' /\ GzReadRun.gz_rdW g' /\ GzReadP.buf_bytes psegsS b bytes m').

  Definition gzungetc_stmtW : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 -> exists f0, forall f, (f0 <= f)%nat ->
      rdo_contract GZUNGETC_DEPTH_S GZUNGETC_TICKS_W f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p /\ 0 < p)
        GzReadRun.gz_rdW (fun _ _ _ => True) GzReadP.no_buf (rdo_hpostW snd p).

   
  

  Definition buf_pre_nl (p : Z) (g : gzst) (b n : Z) : mem -> (N -> option block) -> word -> Prop :=
    fun m L tp => GzReadP.buf_pre psegsS SYS_B sched_fp p g b n m L tp
      /\ forall a, GzReadP.in_buf b n a -> ~ (bv_unsigned tp - 48 <= a < bv_unsigned tp - 40).

   
  Definition gzgetc_nr_stmtP : Prop :=
    forall p g,
      rdo_contract GZGETC_DEPTH_S 0 f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 g) fst p g
        (no_args3 p) (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (rdo_nrpost (-1, g) snd p g).
  Definition gzfread_nr_stmtP : Prop :=
    forall p g b size nitems,
      rdo_contract GZFREAD_DEPTH_S 0 f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (rdo_nrpost (0, [], g) snd p g).
  Definition gzungetc_nr_stmtP : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 ->
      rdo_contract GZUNGETC_DEPTH_S 0 f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (rdo_nrpost (-1, g) snd p g).

   
   
  Definition rdo_contractX {A : Type} (X : DS -> DS -> list block -> list block -> Prop) (D TICKS fentry : Z)
      (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      REP m (bmapS (DState.d_blocks d) LBL) p g ->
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
             /\ X d d' LBL LBL'
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).
   
  Definition rdo_contractK {A : Type} := @rdo_contractX A (GzCallP.gz_lkeep bmapS).

  

  Definition rdo_contractBX {A : Type} (X : DS -> DS -> list block -> list block -> Prop) (dpre : DS -> Prop)
      (D TICKS fentry : Z)
      (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      REP m (bmapS (DState.d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapS (DState.d_blocks d) LBL) tp ->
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
             /\ X d d' LBL LBL'
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).
  Definition rdo_contractKB {A : Type} := @rdo_contractBX A (GzCallP.gz_lkeep bmapS).

   
  Definition rdo_contractXD {A : Type} (X : DS -> DS -> list block -> list block -> Prop) (dpre : DS -> Prop)
      (D TICKS fentry : Z)
      (model : GH -> SMG A) (rv : A -> Z) (p : Z) (g : gzst)
      (args : word -> word -> word -> word -> Prop) (hpre : gzst -> Prop)
      (xpre : mem -> (N -> option block) -> word -> Prop) (W : Z -> Prop)
      (Q : A -> mem -> (N -> option block) -> mem -> (N -> option block) -> Prop) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (lo B : Z),
      args a0 a1 a2 a3 ->
      @GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
        ra sp tp fc lo B ->
      REP m (bmapS (DState.d_blocks d) LBL) p g ->
      GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
      hpre g -> dpre d -> xpre m (bmapS (DState.d_blocks d) LBL) tp ->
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
             /\ X d d' LBL LBL'
             /\ Q res m (bmapS (DState.d_blocks d) LBL) m' (bmapS (DState.d_blocks d') LBL'))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz fentry) fc None m (seg_rom psegsS)).
  Definition rdo_contractKD {A : Type} := @rdo_contractXD A (GzCallP.gz_lkeep bmapS).

  

  Definition rd_file_ok (g : gzst) (d : DS) : Prop :=
    (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
     SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX)
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
     
    /\ - 2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31.

  

  Definition rdo_hpostWRK {A : Type} (gres : A -> gzst) (p : Z) : A -> mem -> (N -> option block) -> mem
      -> (N -> option block) -> Prop :=
    fun res _ _ m' L' => REP m' L' p (gres res) /\ GzReadM.gz_rhinv (gres res) /\ GzReadRun.gz_rdW (gres res)
      /\ (GzStateS.gz_how (gres res) = GzStateS.COPY -> GzStateS.gz_avail_in (gres res) = 0).

  Definition gzgetc_stmtWRK : Prop :=
    forall p g f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdo_contractKD (rd_file_ok g) GZGETC_DEPTH_S GZGETC_TICKS_W f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f g) fst p g
        (no_args3r p)
        (fun g => GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
           /\ GzBoundS.gz_bndU g)
        (fun _ _ _ => True) GzReadP.no_buf
        (fun res m L m' L' => rdo_hpostWRK snd p res m L m' L' /\ -1 <= fst res <= 255).

  Definition gzfread_stmtWRK : Prop :=
    forall p g b size nitems f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      (size * nitems <= GzReadM.GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
      rdo_contractKB (rd_file_ok g) GZFREAD_DEPTH_S GZFREAD_TICKS_W f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f sf f size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p
           /\ 0 < p /\ 0 < b)
        (fun g => GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
           /\ GzBoundS.gz_bndU g)
        (fun m L tp => buf_pre_nl p g b (fread_len size nitems) m L tp
           /\ (forall m1 m2 : mem, prelro0S m1
                 -> (forall x : word, ~ GzReadP.in_buf b (fread_len size nitems) (bv_unsigned x) -> m2 x = m1 x)
                 -> prelro0S m2))
        (GzReadP.in_buf b (fread_len size nitems))
        (fun r _ _ m' L' => let '(_, bytes, g') := r in
           REP m' L' p g' /\ GzReadM.gz_rhinv g' /\ GzReadRun.gz_rdW g'
           /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)
           /\ GzReadP.buf_bytes psegsS b bytes m'
           /\ (exists junk', rw_cells psegsS m' b [CB (Z.to_nat (fread_len size nitems)) junk'])
           /\ Z.of_nat (length bytes) <= fread_len size nitems).

  Definition gzungetc_stmtWRK : Prop :=
    forall p g c f sf, -2147483648 <= c < 2147483648 ->
      (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      rdo_contractKD (rd_file_ok g) GZUNGETC_DEPTH_S GZUNGETC_TICKS_W f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk sf f c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p /\ 0 < p)
        (fun g => GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g
           /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
           /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
           /\ GzBoundS.gz_bndU g)
        (fun _ _ _ => True) GzReadP.no_buf
        (fun res m L m' L' => rdo_hpostWRK snd p res m L m' L'
           /\ (GzStateS.gz_size (snd res) = 0 -> GzStateS.gz_how (snd res) = GzStateS.LOOK /\ GzStateS.gz_again (snd res) = 0)).

   
  Definition gzungetc_nr_stmtPK : Prop :=
    forall p g c, -2147483648 <= c < 2147483648 ->
      rdo_contractX (fun _ _ LBL LBL' => LBL' = LBL) GZUNGETC_DEPTH_S 0 f_gzungetc
        (fun hk => GzRdOpsM.gzungetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 c g) fst p g
        (fun a0 a1 _ _ => a0 = wz c /\ bv_unsigned a1 = p)
        (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (rdo_nrpost (-1, g) snd p g).
  Definition gzgetc_nr_stmtPK : Prop :=
    forall p g,
      rdo_contractX (fun _ _ LBL LBL' => LBL' = LBL) GZGETC_DEPTH_S 0 f_gzgetc
        (fun hk => GzRdOpsM.gzgetc_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 g) fst p g
        (no_args3 p) (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (rdo_nrpost (-1, g) snd p g).
  Definition gzfread_nr_stmtPK : Prop :=
    forall p g b size nitems,
      rdo_contractX (fun _ _ LBL LBL' => LBL' = LBL) GZFREAD_DEPTH_S 0 f_gzfread
        (fun hk => GzRdOpsM.gzfread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr 0) hk 0 0 0 size nitems g)
        (fun r => fst (fst r)) p g
        (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p)
        (fun g => gz_mode g <> GZ_READ) (fun _ _ _ => True) GzReadP.no_buf
        (rdo_nrpost (0, [], g) snd p g).
End GzRdOpsP.
