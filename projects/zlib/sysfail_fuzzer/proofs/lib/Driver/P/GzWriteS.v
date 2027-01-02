(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS StrError GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition GZINIT_STACK_S : Z := 20480.
Definition GZCOMP_STACK_S : Z := 20480.
Definition GZZERO_STACK_S : Z := 20480.
Definition GZWRITE_STACK_S : Z := 20480.
Definition GZWRITEF_STACK_S : Z := 20480.
Definition GZINIT_TICKS_S : Z := 7.
Definition GZCOMP_TICKS_S : Z := 8.
Definition GZZERO_TICKS_S : Z := 8.
Definition GZWRITE_TICKS_S : Z := 8.
Definition GZWRITEF_TICKS_S : Z := 8.

Definition sext32u (len : Z) : Z := if len <? 2 ^ 31 then len else len + (2 ^ 64 - 2 ^ 32).

Section GzWrite.
  Context {rc : runConstT}.

  Variable psegsS : list Segment.
  Variable SYS_B : Z.

  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Definition gz_whandle (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) : Prop :=
    gz_mode g = GZ_WRITE /\ gzrep psegsS gz_defrep gz_infrep m (Lof d LBL) p g /\ gz_have g = 0
    /\ gz_whinv psegsS m (Lof d LBL) p g /\ gz_in_heap (Lof d LBL) g LBL.
  

  Definition gz_whinv_c (m : mem) (L : N -> option block) (p : Z) (g : gzst) : Prop :=
    GzWriteRun.gz_wokwc g
    /\ (gz_size g <> 0 -> exists b s k, gz_in g = Some (b, s) /\ L b = Some k
          /\ rw_cells psegsS m (p + 136) [c8 (gz_ptr_val (blk_addr k) (gz_next_in g))]).
  Definition gz_whandle_c (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) : Prop :=
    gz_mode g = GZ_WRITE /\ gzrep psegsS gz_defrep gz_infrep m (Lof d LBL) p g /\ gz_have g = 0
    /\ gz_whinv_c m (Lof d LBL) p g /\ gz_in_heap (Lof d LBL) g LBL.
  Lemma gz_whandle_whandle_c : forall m d LBL p g, gz_whandle m d LBL p g -> gz_whandle_c m d LBL p g.
  Proof.
    intros m d LBL p g (HM & HR & HH & (W & C) & HI).
    exact (conj HM (conj HR (conj HH (conj (conj (GzWriteRun.gz_wokw_wokwc g W) C) HI)))).
  Qed.

  Definition gz_ahandle (m : mem) (d : DS) (LBL : list block) (p : Z) (g : gzst) : Prop :=
    gz_handle_inv psegsS gz_defrep gz_infrep gz_rhinv (gz_whinv psegsS) m (Lof d LBL) p g
    /\ gz_in_heap (Lof d LBL) g LBL.

  Definition gz_init_z (g : gzst) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g).
  Definition gz_comp_z (g : gzst) (ext : list Z) (flush : Z) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
      (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
  Definition gz_zero_z (g : gzst) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
      (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
  Definition gz_write_z (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
      (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
  Definition gzwrite_z (g : gzst) (a : Z) (src : list Z) (len : Z) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
      (fun hk => GzWrite_m.gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).

  Definition gz_w_post (HP : mem -> DS -> list block -> Z -> gzst -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z) (m : mem) (g : gzst)
      (d : DS) : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
           (gzfp (Lof d LBL) p g) lo m st' d' m' LBL' fc' B
      /\ gz_bkeep d d' LBL (gzfp (Lof d LBL) p g)
      /\ gz_lkeep bmapS d d' LBL LBL'
      /\ HP m' d' LBL' p g'.

  Definition gz_bufkeep (L L' : N -> option block) (g g1 : gzst) : Prop :=
    (forall b s, gz_in g = Some (b, s) -> exists s1, gz_in g1 = Some (b, s1) /\ L' b = L b)
    /\ (forall b s, gz_out g = Some (b, s) -> exists s1, gz_out g1 = Some (b, s1) /\ L' b = L b).

   
  Definition in_bytes_kept (L : N -> option block) (g : gzst) (m m' : mem) : Prop :=
    forall b s k a, gz_in g = Some (b, s) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
      m' (wa a) = m (wa a).

  Definition gz_c_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z)
      (m : mem) (g : gzst) (d : DS) : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g', _), d') := res in
      gz_w_post (fun m1 d1 LBL1 p1 g1 => gz_whandle m1 d1 LBL1 p1 g1 /\ gz_bufkeep (Lof d LBL) (Lof d1 LBL1) g g1)
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((r, g'), d') st' ms'.

  

  Definition gz_c_post_c (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z)
      (m : mem) (g : gzst) (d : DS) : (Z * gzst * list Z) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g', _), d') := res in
      gz_w_post (fun m1 d1 LBL1 p1 g1 => gz_whandle_c m1 d1 LBL1 p1 g1 /\ gz_bufkeep (Lof d LBL) (Lof d1 LBL1) g g1
                                         /\ (gz_whandle m d LBL p g -> gz_whandle m1 d1 LBL1 p1 g1)
                                         /\ gz_avail_in g1 <= gz_avail_in g
                                         /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 ->
                                               exists q1, gz_next_in g1 = GpBuf q1)
                                         /\ in_bytes_kept (Lof d LBL) g m m1)
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((r, g'), d') st' ms'.

  Definition gz_init_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> gz_whandle m d LBL p g -> gz_size g = 0 ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZINIT_STACK_S GZINIT_TICKS_S
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_init_z g d) st
        (gz_w_post gz_whandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_init) fc None m (seg_rom psegsS)).

  Definition gz_comp_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_signed a1 = flush -> 0 <= flush <= 5 -> gz_whandle_c m d LBL p g ->
      (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
         0 < a /\ gz_avail_in g < 2 ^ 31 /\ bytes_at psegsS m a (zbytes (GzWrite_m.zfirst (gz_avail_in g) ext)) /\ GzWrite_m.byte_list ext
         /\ gz_avail_in g <= Z.of_nat (length ext)
         /\ gz_str_kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp a (gz_avail_in g)
         /\ (forall x, a <= x < a + gz_avail_in g -> ~ gzfp (Lof d LBL) p g x)) ->
      ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZCOMP_STACK_S GZCOMP_TICKS_S
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_comp_z g ext flush d) st
        (gz_c_post_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_comp) fc None m (seg_rom psegsS)).

  Definition gz_zero_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B : Z),
      bv_unsigned a0 = p -> gz_whandle m d LBL p g -> 0 < gz_skip g ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZZERO_STACK_S GZZERO_TICKS_S
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_zero_z g d) st
        (gz_w_post gz_whandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_zero) fc None m (seg_rom psegsS)).

  Definition gz_write_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (buf len : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> bv_unsigned a1 = buf -> bv_unsigned a2 = len -> 0 <= len < 2 ^ 31 ->
      (0 < len -> 0 < buf) ->
      gz_whandle m d LBL p g ->
      gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX ->
      bytes_at psegsS m buf (zbytes src) -> len <= Z.of_nat (length src) -> Forall (fun b => 0 <= b < 256) src ->
      gz_str_kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp buf len ->
      (forall x, buf <= x < buf + len -> ~ gzfp (Lof d LBL) p g x) ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZWRITE_STACK_S GZWRITE_TICKS_S
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gz_write_z g buf src len d) st
        (gz_w_post gz_whandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_write) fc None m (seg_rom psegsS)).

  Definition gzwrite_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (buf len : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> bv_unsigned a1 = buf -> 0 <= len < 2 ^ 32 -> bv_unsigned a2 = sext32u len ->
      gz_ahandle m d LBL p g ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 ->
         0 < buf /\ bytes_at psegsS m buf (zbytes src) /\ Z.of_nat (length src) = len /\ Forall (fun b => 0 <= b < 256) src
         /\ gz_str_kept SYS_B sched_fp rclientS (LB ++ LBL) sp tp buf len
         /\ (forall x, buf <= x < buf + len -> ~ gzfp (Lof d LBL) p g x)) ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX) ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZWRITEF_STACK_S GZWRITEF_TICKS_S
        m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (gzwrite_z g buf src len d) st
        (gz_w_post gz_ahandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzwrite) fc None m (seg_rom psegsS)).

  Definition gzwrite_null_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (m : mem) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F (ret_pc ra) fc None m (seg_rom psegsS).
  Definition gzwrite_null_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem),
      bv_unsigned a0 = 0 -> mem_inv psegsS m ->
      evt psegsS (gzwrite_null_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzwrite) fc None m (seg_rom psegsS)).
End GzWrite.
