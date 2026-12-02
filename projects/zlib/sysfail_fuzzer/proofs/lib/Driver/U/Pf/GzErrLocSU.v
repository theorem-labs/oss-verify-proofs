(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Open Scope Z_scope.

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzErrLoc.
  Context {rc : runConstT}.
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
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.

  #[local] Abbreviation cpre := (GC.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

  Definition loc_msg_slack (m : mem) (a : Z) (s : list Z) (slack : list byte) : Prop :=
    Mem.bytes_at psegsUS m (a + Z.of_nat (length s) + 1) slack
    /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack).
  Definition loc_kept_ro (LBs : list block) (sp tp : word) (a n : Z) : Prop :=
    forall x, a <= x < a + n ->
      (rclientS LBs (bv_unsigned sp) x /\ ~ GC.gz_xsys AddrUS.d_fabsent sched_fp tp x)
      \/ Mem.ro_addr psegsUS (Z_to_bv 64 x) = true.
  Definition loc_error_lookup_keep (g : gzst) (d d' : DS) : Prop :=
    forall (x : N) (e : bptr * Z),
      ZHooksD.blk_lookup x (DState.d_blocks d) = Some e -> gz_msg_freed g <> Some x ->
      ZHooksD.blk_lookup x (DState.d_blocks d') = Some e.
  Definition loc_error_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (LB LBL : list block) (lo B p : Z) (g : gzst) (L : N -> option block) (m : mem) (d : DS)
      : (gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '(g', d') := res in
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsUS)
      /\ cpost sp tp LB LBL (GzOpenS.gz_error_x L p g) lo m st' d' m' LBL' fc B
      /\ GC.gz_bkeep d d' LBL (GzOpenS.gz_error_x L p g)
      /\ GC.gz_lkeep bmapS d d' LBL LBL'
      /\ gzrep psegsUS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p g'
      /\ gz_in_heap (bmapS (DState.d_blocks d') LBL') g' LBL'.
  Definition loc_error_postC (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (LB LBL : list block) (lo B p : Z) (g : gzst) (L : N -> option block) (m : mem) (d : DS)
      : (gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' =>
      loc_error_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g L m d res st' ms'
      /\ loc_error_lookup_keep g d (snd res).
  Definition loc_msg_avoids_x (L : N -> option block) (p : Z) (g : gzst) (a n : Z) : Prop :=
    forall x, a <= x < a + n -> ~ GzOpenS.gz_error_x L p g x.
  Definition loc_error_postD (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (LB LBL : list block) (lo B p : Z) (g : gzst) (L : N -> option block) (m : mem) (d : DS)
      : (gzst * DS) -> PState -> machine_state -> Prop :=
    fun res st' ms' =>
      exists (F' : bvmap 5 word) (fc' : bv 32),
        (forall k, bv_unsigned k <> 10 ->
           LinuxProcessSemantics.Riscv.Sem.reg_get F' k = LinuxProcessSemantics.Riscv.Sem.reg_get F k)
        /\ loc_error_postC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F' fc' LB LBL lo B p g L m d res st' ms'.
  Definition loc_error_stmtD : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      bv_unsigned a0 = p -> (0 < p /\ p mod 8 = 0) -> bv_signed a1 = err -> gz_s32 err ->
      match msg with
      | None => bv_unsigned a2 = 0
      | Some s => GzOpenS.cstr psegsUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
                  /\ exists slack : list byte, loc_msg_slack m (bv_unsigned a2) s slack
                       /\ loc_kept_ro (LB ++ LBL) sp tp (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ loc_msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                            (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                       /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
      end ->
      GzPathS.gz_path_ok g ->
      gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
      gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL ->
      cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GzOpenS.gz_error_z g err msg d) st
        (loc_error_postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g (bmapS (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
End GzErrLoc.
