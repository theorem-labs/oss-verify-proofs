(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Exec ITree Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS ZHooksS GzErrorS StrError GzWrite_m GzWriteRun
  GzWriteRunPf GzRunFacts GzErrorRun SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzWriteS GzOpenS ZliftSKitP SysCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzFpKeepP GzLkeepSeqP GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzWalkKitFrameP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzOpenSU GzWriteDSU GzWriteSUc GzWriteSUw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWritePf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzwriteWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module GKF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitFrameP.
Module GLS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzLiftSeqP.
Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.
Module GDS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzDpostSeqP.
Module DRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Notation wz z := (Z_to_bv 64 z).

 
Lemma gzw_whinv_frame : GZ_WHINV_FRAME psegsUS (GC.gz_whinv psegsUS).
Proof.
  intros m m' L L' p g (W & NX) WM HL HA. split; [exact W|].
  intros SZ. destruct (NX SZ) as (b & s & k & Hin & Hk & C). exists b, s, k.
  split; [exact Hin|]. split.
  - rewrite (HL b); [exact Hk|]. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_in g b s Hin).
  - apply (rw_cells_agree psegsUS m m' (p + 136) _ C WM). intros a Ha. apply HA. left. cbn [cells_size csize c8] in Ha. lia.
Qed.



Definition gzw_slack : list byte :=
  map (fun i => match seg_rom psegsUS (Mem.wa (AddrUS.a_gzwrite_1 + 37 + Z.of_nat i)) with
                | Some b => b | None => Z_to_bv 8 0 end) (seq 0 7).
Lemma gzw_msg_ro : ro_bytes_b psegsUS AddrUS.a_gzwrite_1 (zbytes (GzWrite_m.MSG_INTLEN ++ [0])) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gzw_slack_ro : ro_bytes_b psegsUS (AddrUS.a_gzwrite_1 + Z.of_nat (length GzWrite_m.MSG_INTLEN) + 1) gzw_slack = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gzw_msg_len : Z.of_nat (length GzWrite_m.MSG_INTLEN) = 36.
Proof. vm_compute. reflexivity. Qed.
Lemma gzw_msg_roaddr : forall x, AddrUS.a_gzwrite_1 <= x < AddrUS.a_gzwrite_1 + 44 ->
  Mem.ro_addr psegsUS (Z_to_bv 64 x) = true.
Proof.
  intros x Hx.
  assert (FB : forallb (fun i => Mem.ro_addr psegsUS (Z_to_bv 64 (AddrUS.a_gzwrite_1 + Z.of_nat i))) (seq 0 44) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in FB.
  specialize (FB (Z.to_nat (x - AddrUS.a_gzwrite_1)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in FB by lia. replace (AddrUS.a_gzwrite_1 + (x - AddrUS.a_gzwrite_1)) with x in FB by lia. exact FB.
Qed.
Lemma gzw_msg_chars : Forall (fun c => 0 < c < 256) GzWrite_m.MSG_INTLEN.
Proof.
  assert (FB : forallb (fun c => (0 <? c) && (c <? 256)) GzWrite_m.MSG_INTLEN = true) by (vm_compute; reflexivity).
  apply Forall_forall. rewrite forallb_forall in FB. intros c Hc. specialize (FB c Hc).
  apply andb_prop in FB. destruct FB as [F1 F2]. apply Z.ltb_lt in F1, F2. lia.
Qed.
Lemma gzw_slack_len : length gzw_slack = 7%nat.
Proof. reflexivity. Qed.
 
Lemma gzw_msg_lo47 : AddrUS.a_gzwrite_1 + 44 <= 2 ^ 47.
Proof. apply Z.leb_le. vm_compute. reflexivity. Qed.

Section GzwriteProofU.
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
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
   
  Variables (GZ_OFF_MAX GZWRITEF_DEPTH_U : Z).
   
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Variable GZWRITE_DEPTH_U : Z.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation ahandle := (GW.gz_ahandle psegsUS bmapS gz_defrep gz_infrep gz_rhinv).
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

  #[local] Abbreviation whandle := (GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep).
   
  Definition loc_write_stmtU : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (buf len : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> GzHandleSU.gz_ptrU p -> bv_unsigned a1 = buf -> bv_unsigned a2 = len -> 0 <= len < 2 ^ 31 ->
      whandle m d LBL p g -> (0 < len -> GzBoundS.gz_lowU g) ->
      (0 < len -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX) ->
      (0 < len -> 0 < buf /\ buf + len < 2 ^ 63) ->
      bytes_at psegsUS m buf (zbytes src) -> Z.of_nat (length src) = len -> Forall (fun b => 0 <= b < 256) src ->
      GC.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp buf len ->
      (forall x, buf <= x < buf + len -> ~ gzfp (Lof d LBL) p g x) ->
      cpre GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GW.gz_write_z g buf src len d) st
        (GW.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS whandle
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gz_write) fc None m (seg_rom psegsUS)).

   
  Definition gzwrite_stmtU_loc : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (buf len : Z) (src : list Z) (lo B : Z),
      bv_unsigned a0 = p -> 0 < p -> GzHandleSU.gz_ptrU p -> bv_unsigned a1 = buf -> 0 <= len < 2 ^ 32 ->
      bv_unsigned a2 = GW.sext32u len ->
      ahandle m d LBL p g ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 ->
         bytes_at psegsUS m buf (zbytes src) /\ Z.of_nat (length src) = len /\ Forall (fun b => 0 <= b < 256) src
         /\ GC.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB sp tp buf len
         /\ (forall x, buf <= x < buf + len -> ~ gzfp (Lof d LBL) p g x)
         /\ 0 < buf /\ buf + len < 2 ^ 63) ->
      (gz_mode g = GZ_WRITE -> 0 < len < 2 ^ 31 ->
         gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX /\ GzBoundS.gz_lowU g) ->
      cpre GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D m st d LB LBL ra sp tp fc lo B ->
      implM psegsUS (GW.gzwrite_z g buf src len d) st
        (GW.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS ahandle
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrUS.f_gzwrite) fc None m (seg_rom psegsUS)).

   
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GDS.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis FRH : GZ_RHINV_FRAME psegsUS gz_rhinv.
   
  Hypothesis DEPTH32 : 32 <= GZWRITEF_DEPTH_U.
  Hypothesis DEPTHE : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 32 <= GZWRITEF_DEPTH_U.
  Hypothesis DEPTHW : 0 <= GZWRITE_DEPTH_U /\ GZWRITE_DEPTH_U + 32 <= GZWRITEF_DEPTH_U.
   
  Hypothesis GZW : loc_write_stmtU.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
   
  Hypothesis GZE : loc_error_stmtD.
   
  Hypothesis GWRUN : GzWriteRun.gz_write_run_stmt.
   
  Hypothesis GZ_RPRES_TRANS : GDS.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GDS.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RCLIENT_MONO : GC.GZ_RCLIENT_MONO rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis LOOKUP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis BKEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
   
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsUS (Z_to_bv 64 x) = true) -> str_out a n.

   
  Lemma gzw_errx_fp : forall (L : N -> option block) (m : mem) (p : Z) (g : gzst) (a : Z),
    gzrep psegsUS gz_defrep gz_infrep m L p g -> GzOpenS.gz_error_x L p g a -> gzfp L p g a.
  Proof using Type.
    intros L m p g a Hrep [Ha|[Ha|(b & HF & (b' & k & Hb' & Hk & Hr))]]; [left; lia| left; lia|].
    destruct Hb' as [<-|[]].
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & HS & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP).
    unfold gz_msg_freed in HF. destruct (gz_msg g) as [|b0 s0] eqn:EM; [discriminate HF|].
    destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as <-.
    pose proof (in_owned_msg g b0 s0 EM) as HO.
    right. exists b0, k. split; [change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HO|].
    split; [exact (owned_not_self L g p b0 HAP HS HO)|]. split; [exact Hk| exact Hr].
  Qed.

   
  Lemma gzw_errx_not_state : forall (L : N -> option block) (m : mem) (p : Z) (g : gzst) (a : Z),
    gzrep psegsUS gz_defrep gz_infrep m L p g -> p <= a < p + 248 -> ~ (p + 120 <= a < p + 124) ->
    ~ (p + 128 <= a < p + 136) -> ~ GzOpenS.gz_error_x L p g a.
  Proof using Type.
    intros L m p g a Hrep Ha N1 N2 [H|[H|(b & HF & (b' & k & Hb' & Hk & Hr))]]; [exact (N1 H)| exact (N2 H)|].
    destruct Hb' as [<-|[]].
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & HS & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP).
    unfold gz_msg_freed in HF. destruct (gz_msg g) as [|b0 s0] eqn:EM; [discriminate HF|].
    destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as <-.
    pose proof (HAP b0 k (in_owned_msg g b0 s0 EM) Hk). lia.
  Qed.

   
  Lemma gzw_state_not_ro : forall (L : N -> option block) (m : mem) (p : Z) (g : gzst) (x : Z),
    gzrep psegsUS gz_defrep gz_infrep m L p g -> mem_inv psegsUS m -> p <= x < p + 248 ->
    Mem.ro_addr psegsUS (Z_to_bv 64 x) = false.
  Proof using Type.
    intros L m p g x Hrep MI Hx.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & (_ & (_ & _ & W)) & _).
    pose proof (W (x - p) ltac:(cbn [gz_cells cells_size csize c4 c8 Nat.add]; lia)) as V.
    replace (p + (x - p)) with x in V by lia. unfold Mem.wa in V.
    destruct (m (Z_to_bv 64 x)) eqn:E; [exact (MI _ _ E)| exact (Mem.wview_not_ro psegsUS m _ V E)].
  Qed.

   
  Lemma gzw_fp_in_blks : forall (LB LBL : list block) (m : mem) (d : DS) (p : Z) (g : gzst) (a : Z),
    gzrep psegsUS gz_defrep gz_infrep m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g LBL ->
    gzfp (Lof d LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a.
  Proof using Type.
    intros LB LBL m d p g a Hrep (_ & HIN & _) [Ha|(b & k & Hb & _ & Hk & Hr)].
    - destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & (k & Hk & HA & HN) & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & Hk1 & HI).
      rewrite Hk in Hk1. injection Hk1 as <-. exists k. split; [apply in_or_app; right; exact HI| lia].
    - destruct (HIN b Hb) as (k1 & Hk1 & HI). rewrite Hk in Hk1. injection Hk1 as <-.
      exists k. split; [apply in_or_app; right; exact HI| exact Hr].
  Qed.

   
  Lemma gzw_fp_below : forall (st : PState) (LB LBL : list block) (m : mem) (d : DS) (p : Z) (g : gzst) (a : Z),
    RHEAP st (LB ++ LBL) m -> gzrep psegsUS gz_defrep gz_infrep m (Lof d LBL) p g -> gz_in_heap (Lof d LBL) g LBL ->
    gzfp (Lof d LBL) p g a -> 0 <= a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st LB LBL m d p g a HR Hrep (_ & HIN & _) [Ha|(b & k & Hb & _ & Hk & Hr)].
    - destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & (k & Hk & HA & HN) & _).
      destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & Hk1 & HI).
      rewrite Hk in Hk1. injection Hk1 as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact HI)) as (B0 & B1 & B2). lia.
    - destruct (HIN b Hb) as (k1 & Hk1 & HI). rewrite Hk in Hk1. injection Hk1 as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact HI)) as (B0 & B1 & B2). lia.
  Qed.

   
  Lemma gzw_rclient_app : forall (L1 L2 : list block) (s a : Z), rclientS L1 s a -> rclientS (L1 ++ L2) s a.
  Proof using GZ_RCLIENT_MONO.
    intros L1 L2 s a H. apply (GZ_RCLIENT_MONO L1 (L1 ++ L2) s s a H (Z.le_refl s)).
    intros (k & Hk & Hr). exists k. split; [apply in_or_app; left; exact Hk| exact Hr].
  Qed.
  Theorem gzwrite_proofU_loc : gzwrite_stmtU_loc.
  Proof using BKEEP BMAP_IN DEPTH32 DEPTHE DEPTHW FDH FIH FRH GWRUN GZE GZERROR_STACK_S GZW GZWRITEF_DEPTH_U
    GZWRITE_DEPTH_U GZ_HEAP_APART_XSYS GZ_OFF_MAX GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RCLIENT_ABOVE
    GZ_RCLIENT_MONO GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RPRES_BLK GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK
    GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW GZ_SCHED_FRAME GZ_STR_OUT_RO GZ_TLS_CLIENT LOOKUP NODUP RATPS RHEAP
    TLSB0 bmapS gz_defrep gz_infrep gz_rhinv lbl_relS prelro0S rauxv_okS rc rclientS rpresS sched_fp sched_rep str_out.
    unfold gzwrite_stmtU_loc.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL
           p g buf len src lo B Ha0 Hp0 Hptr Ha1 Hlen Ha2 HAH HWR HBND PRE.
    pose proof GzWriteDS.ticks_values_D as (_ & TVW & TVWF).
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (A0 : a0 = wz p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
    pose proof HAH as HAH0. destruct HAH0 as ((Hrep & HRD & HWRI) & HHEAP).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hc & L1 & L2 & L3 & L4 & HRG & Hrest & HBF & HMD & HAP).
    pose proof (rw_cells_bound psegsUS _ _ _ Hc) as [CB0 CB1]. cbn [gz_cells cells_size csize c4 c8] in CB1.
    assert (PB : 0 < p /\ p + 248 <= ATOP).
    { split; [exact Hp0|]. pose proof (gzw_fp_below st LB LBL m d p g (p + 247) HR Hrep HHEAP ltac:(left; lia)). lia. }
    unfold gz_ranges, gz_s32, gz_u32, gz_s64 in HRG.
    destruct HRG as (RHV & RPO & RMD & RFD & RSZ & RWT & RDI & RJK & RHW & RAG & RST & REF & RPS & RLV & RSG & RRS & RFN
                     & RSK & RER & RAI & RAO).
     
    pose proof (GK.gzk_cells_nth psegsUS m p _ 4%nat Hc ltac:(cbn [gz_cells length]; lia)) as CMD.
    pose proof (GK.gzk_cells_nth psegsUS m p _ 14%nat Hc ltac:(cbn [gz_cells length]; lia)) as CAG.
    pose proof (GK.gzk_cells_nth psegsUS m p _ 23%nat Hc ltac:(cbn [gz_cells length]; lia)) as CER.
    cbn [gz_cells firstn nth cells_size csize c4 c8 Nat.add] in CMD, CAG, CER.
    change (Z.of_nat 24) with 24 in CMD. change (Z.of_nat 76) with 76 in CAG. change (Z.of_nat 120) with 120 in CER.
     
    assert (EVSP : forall P, evt psegsUS P (MS (mkR ra (wz SP) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                                  s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                             F (wz AddrUS.f_gzwrite) fc None m (seg_rom psegsUS)) ->
                     evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                                  s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                             F (wz AddrUS.f_gzwrite) fc None m (seg_rom psegsUS))).
    { intros P H. unfold SP in H. rewrite Z_to_bv_bv_unsigned in H. exact H. }
    unfold GW.gzwrite_z, GzWrite_m.gzwrite_m.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? ZIface.Z_OK) && (gz_again g =? 0))) eqn:BAD.
    -  
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (0, g) d st _ _)).
      apply implM_ret.
      apply EVSP.
      apply (gw_pro _ SP lo m F fc ra gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 HMI HSTK ltac:(clear - HLOD DEPTH32; lia)).
      intros m1 MU1 WM1 MI1 ST1 FR1.
       
      assert (AG1 : forall a, gzfp (Lof d LBL) p g a -> m1 (Mem.wa a) = m (Mem.wa a)).
      { intros a Ha. pose proof (gzw_fp_below st LB LBL m d p g a HR Hrep HHEAP Ha) as Hb. apply MU1. cbn [outside].
        assert (HWA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; clear - Hb AH; lia).
        rewrite HWA. split; [clear - Hb HATL HLOD DEPTH32; lia| exact I]. }
      assert (KC : forall A cs, rw_cells psegsUS m A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                     rw_cells psegsUS m1 A cs).
      { intros A cs H HA HB. apply (rw_cells_agree psegsUS m m1 A cs H WM1). intros a Ha. apply AG1. left.
        clear - Ha HA HB; lia. }
      apply (gw_ptr _ p m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6 ltac:(lia) ltac:(destruct Hptr as [_ P8]; exact P8)).
      assert (RET0 : forall x13, evt psegsUS
                (GW.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS ahandle
                   ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d (0, g, d) st)
                (MS (mkR ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 x13 (wz 31153) a5 a6 a7 s2 s3 s4
                         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz GW_84) fc None m1 (seg_rom psegsUS))).
      { intros x13.
        apply (gw_ret0 _ m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 x13 (wz 31153) a5 a6 a7 s2 s3 s4 s5 s6
                 s7 s8 s9 s10 s11 t3 t4 t5 t6).
        apply (gw_epi _ SP lo 0 ra s0 s1 s2 m1 F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 x13 (wz 31153) a5 a6 a7 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3 t4 t5 t6 ltac:(lia) MI1 ST1 ltac:(clear - HLOD DEPTH32; lia) FR1).
        intros _. apply evt_done.
        replace (wz SP) with sp by (unfold SP; symmetry; apply Z_to_bv_bv_unsigned).
        assert (CP1 : GC.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
                        (fun _ => False) lo m st d m1 LBL fc B).
        { replace (SP + -32) with (bv_unsigned sp - 32) in MU1, ST1, FR1 by (unfold SP; lia).
          exact (GKF.gzk_post_push psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                   GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D 32 m st d LB LBL ra sp tp fc lo B m1 [C8 s2; C8 s1; C8 s0; C8 ra]
                   ltac:(lia) PRE MU1 WM1 MI1 ST1 FR1 eq_refl). }
        apply (GKF.gzk_wpost psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                 ahandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d 0 g d st
                 t0 t1 t2 a1 a2 x13 (wz 31153) a5 a6 a7 t3 t4 t5 t6 F fc m1 LBL (fun _ => False) CP1).
        - intros a [].
        - intros x e H. left. exact H.
        - intros x e k _ _ H. exact (BMAP_IN _ _ _ _ H).
        - split; [| exact HHEAP].
          exact (gz_handle_inv_agree psegsUS gz_defrep gz_infrep gz_rhinv (GC.gz_whinv psegsUS) m m1 (Lof d LBL) (Lof d LBL)
                   p g FDH FIH FRH gzw_whinv_frame (conj Hrep (conj HRD HWRI)) WM1 (fun _ _ => eq_refl) AG1). }
      unfold GZ_WRITE in BAD.
      destruct (Z.eqb_spec (gz_mode g) 31153) as [EM|EM].
      +  
        cbn [negb orb] in BAD.
        destruct (Z.eqb_spec (gz_err g) ZIface.Z_OK) as [EE|EE]; [cbn in BAD; discriminate BAD|].
        destruct (Z.eqb_spec (gz_again g) 0) as [EA|EA]; [|cbn in BAD; discriminate BAD].
        rewrite EM in CMD. rewrite EA in CAG.
        apply (gw_errE _ p (gz_err g) m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 a1 a2 (wz 0) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3 t4 t5 t6 ltac:(lia) ltac:(lia) RER ltac:(exact EE)
                 (KC _ _ CMD ltac:(lia) ltac:(cbn; lia)) (KC _ _ CER ltac:(lia) ltac:(cbn; lia))
                 (KC _ _ CAG ltac:(lia) ltac:(cbn; lia))).
        apply RET0.
      + apply (gw_mode _ p (gz_mode g) m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 a1 a2 (wz 0) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3 t4 t5 t6 ltac:(lia) ltac:(lia) RMD EM (KC _ _ CMD ltac:(lia) ltac:(cbn; lia))).
        apply RET0.
    -  
      unfold GZ_WRITE in BAD.
      assert (EM : gz_mode g = 31153).
      { destruct (Z.eqb_spec (gz_mode g) 31153) as [E|E]; [exact E| cbn [negb orb] in BAD; discriminate BAD]. }
      assert (EEA : gz_err g = 0 \/ (gz_err g <> 0 /\ gz_again g <> 0)).
      { destruct (Z.eqb_spec (gz_mode g) 31153) as [_|E]; [| exfalso; exact (E EM)].
        cbn [negb orb] in BAD.
        destruct (Z.eqb_spec (gz_err g) ZIface.Z_OK) as [E|E]; [left; exact E|]. right. split; [exact E|].
        destruct (Z.eqb_spec (gz_again g) 0) as [E2|E2]; [cbn in BAD; discriminate BAD| exact E2]. }
      destruct (HWRI EM) as (HAV & HWI).
      pose proof HWI as HWI0. destruct HWI0 as ((HWK & HXA & HXB & HXC) & HNX).
      pose proof (SysCellsP.sys_cells_wf psegsUS AddrUS.d_fabsent m _ HSYS) as SWd.
      pose proof (GzErrorRun.gz_error_none_runL ZHooksD.G0 g ZIface.Z_OK (gz_blks g) HXA (Permutation_refl _)) as RL1.
      destruct (RL1 (ZHooksS.gs0 d) SWd) as (a1g & gh1 & es1 & E1 & LG1 & SC1 & CF1 & EV1 & TK1 & NT1 & _ & _ & SW1 & HR1).
      destruct HR1 as [_ EA1].
      cbv beta iota.
      pose (M2 := fun (g0 : gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) =>
                    if 2147483648 <=? len
                    then ZIface.sbind (GzErrorS.gz_error_h hk g0 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
                           (fun g1 => ZIface.sret (0, g1))
                    else GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g0 buf src len).
      pose (Q1 := fun (r : gzst * DS) (s1' : PState) (ms1 : machine_state) =>
        exists m1 : mem,
          Frame.munch [(SP + -32, SP)] m m1 /\ Frame.wmono psegsUS m m1 /\ mem_inv psegsUS m1
          /\ stk psegsUS m1 lo (SP + -32) /\ rw_cells psegsUS m1 (SP + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
          /\ loc_error_postD (wz GW_58) (wz (SP + -32)) gp tp (wz p) a1 a2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
               (Lof d LBL) m1 d r s1' ms1
          /\ (fst r = a1g /\ DState.d_sched32 (snd r) = DState.d_sched32 d /\ DState.d_cfg (snd r) = DState.d_cfg d
              /\ DState.d_alloc_n (snd r) = ZHooksS.gs_tick gh1)).
      pose (Pc := fun ms' : machine_state => exists (m1 : mem) (x13 : word),
          Frame.munch [(SP + -32, SP)] m m1 /\ Frame.wmono psegsUS m m1 /\ mem_inv psegsUS m1
          /\ stk psegsUS m1 lo (SP + -32) /\ rw_cells psegsUS m1 (SP + -32) [C8 s2; C8 s1; C8 s0; C8 ra]
          /\ ms' = MS (mkR (wz GW_58) (wz (SP + -32)) gp tp t0 t1 t2 (wz p) a1 (wz p) (wz 0) (wz 0) x13 (wz 31153) a5 a6 a7
                         a2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz AddrUS.f_gz_error) fc None m1 (seg_rom psegsUS)).
      refine (GLS.gzl_seq raw_malloc raw_free psegsUS gzst (Z * gzst) ZHooksD.G0
                (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) M2 d 0 0 8 8 (gz_blks g)
                (fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g ZIface.Z_OK None None)
                (fun g1 => gz_blks g1) (fun _ _ _ => True) st Q1 _ _ SWd RL1 _ _ _ _).
      +  
        intros g1 kept [_ EG1]. subst g1.
        pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None (conj HWK (conj HXA (conj HXB HXC)))) as W1.
        unfold M2. destruct (Z.leb_spec 2147483648 len) as [LEN|LEN].
        *  
          eapply (GzRunFacts.gz_runL_weaken (1 + 0) (1 + 0) 8 8); [lia| lia| intros; exact I|].
          apply (GzRunFacts.gz_runL_bind 1 1 0 0) with
            (R1 := fun g2 kept' => Permutation (gz_blks g2) kept'
                                   /\ exists alloc, g2 = gz_error_m (gz_error_m g ZIface.Z_OK None None) GzWrite_m.ZW_DATA_ERROR
                                                         (Some GzWrite_m.MSG_INTLEN) alloc)
                 (R := fun _ _ => True); [lia| |].
          -- apply GzErrorRun.gz_error_runL; [exact (proj1 (proj2 W1))| apply Permutation_refl|].
             intros s Es b. injection Es as <-. destruct W1 as (_ & _ & _ & PC1).
             unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1.
             apply GzWriteRunPf.req_okT_of_bool. unfold gz_msg_size.
             assert (LM : Z.of_nat (length GzWrite_m.MSG_INTLEN) = 36) by (vm_compute; reflexivity).
             rewrite LM. apply andb_true_intro. split; apply Z.leb_le; clear - PC1; lia.
          -- intros r kept' _. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
        *  
          destruct (Z.eq_dec len 0) as [L0|L0].
          -- subst len. unfold GzWrite_m.gz_write_m. cbn [Z.eqb].
             apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
          -- destruct (HWR EM ltac:(lia)) as (BYT & LSRC & FSRC & _).
             eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [lia| lia| intros; exact I|].
             apply GzRunFacts.gz_runL_of_runS_lfr; [| apply GzWriteRunPf.lfr_write].
             apply GWRUN; [exact W1| clear - LEN L0 Hlen; lia| unfold GzWrite_m.zlen; clear - LSRC; lia| exact FSRC].
      +  
        intros g1. unfold M2. apply GzRunFacts.gz_lfr_if.
        * apply (GzRunFacts.gz_lfr_bind ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR
                                                               (Some GzWrite_m.MSG_INTLEN))
                   (fun g2 _ => ZIface.sret (0, g2))).
          -- apply GzWriteRunPf.lfr_error_h.
          -- intros g2. apply GzRunFacts.gz_lfr_ret.
        * apply GzWriteRunPf.lfr_write.
      +  
        apply (implM_evt psegsUS _ st Q1 Pc).
        * apply EVSP.
          apply (gw_pro _ SP lo m F fc ra gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6 HMI HSTK ltac:(clear - HLOD DEPTH32; lia)).
          intros m1 MU1 WM1 MI1 ST1 FR1.
          assert (AG1 : forall a, gzfp (Lof d LBL) p g a -> m1 (Mem.wa a) = m (Mem.wa a)).
          { intros a Ha. pose proof (gzw_fp_below st LB LBL m d p g a HR Hrep HHEAP Ha) as Hb. apply MU1. cbn [outside].
            assert (HWA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; clear - Hb AH; lia).
            rewrite HWA. split; [clear - Hb HATL HLOD DEPTH32; lia| exact I]. }
          assert (KC : forall A cs, rw_cells psegsUS m A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                         rw_cells psegsUS m1 A cs).
          { intros A cs H HA HB. apply (rw_cells_agree psegsUS m m1 A cs H WM1). intros a Ha. apply AG1. left.
            clear - Ha HA HB; lia. }
          apply (gw_ptr _ p m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                   s11 t3 t4 t5 t6 ltac:(lia) ltac:(destruct Hptr as [_ P8]; exact P8)).
          rewrite EM in CMD.
          destruct EEA as [E0|(E0 & EA0)].
          -- rewrite E0 in CER.
             apply (gw_pass0 _ p m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 a1 a2 (wz 0) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                      s8 s9 s10 s11 t3 t4 t5 t6 ltac:(lia) ltac:(lia) (KC _ _ CMD ltac:(lia) ltac:(cbn; lia))
                      (KC _ _ CER ltac:(lia) ltac:(cbn; lia))).
             apply (gw_clr _ m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 (wz 0) (wz 31153) a5 a6 a7 s2 s3
                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
             apply evt_done. exists m1, (wz 0). split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|].
             split; [exact ST1|]. split; [exact FR1| reflexivity].
          -- apply (gw_pass1 _ p (gz_err g) (gz_again g) m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 a1 a2 (wz 0) a4
                      a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 ltac:(lia) ltac:(lia) RER E0 RAG EA0
                      (KC _ _ CMD ltac:(lia) ltac:(cbn; lia)) (KC _ _ CER ltac:(lia) ltac:(cbn; lia))
                      (KC _ _ CAG ltac:(lia) ltac:(cbn; lia))).
             apply (gw_clr _ m1 F fc ra (wz (SP + -32)) gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 (wz (gz_again g)) (wz 31153) a5
                      a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
             apply evt_done. exists m1, (wz (gz_again g)). split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|].
             split; [exact ST1|]. split; [exact FR1| reflexivity].
        * intros ms' (m1 & x13 & MU1 & WM1 & MI1 & ST1 & FR1 & ->).
          assert (AG1 : forall a, gzfp (Lof d LBL) p g a -> m1 (Mem.wa a) = m (Mem.wa a)).
          { intros a Ha. pose proof (gzw_fp_below st LB LBL m d p g a HR Hrep HHEAP Ha) as Hb. apply MU1. cbn [outside].
            assert (HWA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; clear - Hb AH; lia).
            rewrite HWA. split; [clear - Hb HATL HLOD DEPTH32; lia| exact I]. }
          assert (UP : bv_unsigned (wz p) = p) by (rewrite unsigned_lit by (clear - PB AH; lia); reflexivity).
          pose proof (gzrep_agree psegsUS gz_defrep gz_infrep m m1 (Lof d LBL) (Lof d LBL) p g FDH FIH Hrep WM1
                        (fun _ _ => eq_refl) AG1) as HREP1.
          assert (HPRE1 : cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m1 st d LB LBL (wz GW_58) (wz (SP + -32)) tp fc lo B).
          { apply (GK.gzk_cpre_lower psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                     GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                     GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D 32 GZERROR_STACK_S GzOpenS.GZERROR_TICKS m m1 st d LB LBL ra
                     (wz GW_58) sp tp fc lo B).
            - lia.
            - destruct DEPTHE; lia.
            - destruct DEPTHE; lia.
            - unfold GzOpenS.GZERROR_TICKS; rewrite TVWF; lia.
            - exact PRE.
            - intros x Hx. apply MU1. cbn [outside]. split; [unfold SP; clear - Hx; lia| exact I].
            - intros a Ha HP. apply (DRA.magree_of_munch psegsUS _ m m1 MU1 WM1 a Ha). cbn [outside].
              split; [unfold SP; clear - HP; lia| exact I].
            - exact WM1.
            - exact MI1.
            - exact ST1.
            - rewrite Zminus_mod, HSP16. reflexivity.
            - unfold GW_58. vm_compute. reflexivity. }
          eapply implM_mono.
          { exact (GLS.gzl_implM_leaves psegsUS gzst (GzOpenS.gz_error_z g ZIface.Z_OK None) d st _ _ _
                     (GZE (wz GW_58) (wz (SP + -32)) gp tp t0 t1 t2 (wz p) a1 (wz p) (wz 0) (wz 0) x13 (wz 31153) a5 a6 a7 a2
                          s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st d LB LBL p g ZIface.Z_OK None lo B
                          UP Hptr ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_OK; lia)
                          ltac:(vm_compute; reflexivity) HXC HREP1 HHEAP HPRE1)
                     (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                        (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) d a1g gh1 E1)). }
          intros r s1' ms1 [HQ HLV]. exists m1.
          split; [exact MU1|]. split; [exact WM1|]. split; [exact MI1|]. split; [exact ST1|]. split; [exact FR1|].
          split; [exact HQ|]. destruct HLV as (LV1 & LV2 & LV3 & LV4 & _).
          split; [exact LV1|]. split; [exact LV2|]. split; [exact LV3| exact LV4].
      +  
        intros a1x d1 st1 ms1 (m1 & MU1 & WM1 & MI1 & ST1 & FR1 & (F1 & fc1 & _ & (POST & LKP)) & (EA & ES1 & EC1 & EAL1)).
        cbn [fst snd] in EA, ES1, EC1, EAL1, LKP. subst a1x. subst a1g.
        unfold loc_error_post in POST.
        destruct POST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m2 & LBL1
                          & -> & CP1 & BK1 & LK1 & REP2 & HEAP2).
        set (g1 := gz_error_m g ZIface.Z_OK None None) in *.
        assert (FG1 : gz_mode g1 = gz_mode g /\ gz_have g1 = gz_have g /\ gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g
                      /\ gz_in g1 = gz_in g /\ gz_next_in g1 = gz_next_in g /\ gz_size g1 = gz_size g)
          by (repeat split; reflexivity).
        destruct FG1 as (FMD & FHV & FPS & FSK & FIN & FNX & FSZ).
        pose proof (GzErrorRun.gz_error_m_wokw g ZIface.Z_OK None None (conj HWK (conj HXA (conj HXB HXC)))) as W1.
        assert (N0 : GzRunS.gz_ntick es1 = 0%nat) by lia.
        assert (EAL : DState.d_alloc_n d1 = DState.d_alloc_n d).
        { rewrite EAL1, TK1. unfold GzRunFacts.gz_tick_end. rewrite N0. reflexivity. }
        pose proof CP1 as CP1'.
        destruct CP1' as ((MI2 & STK2 & AUX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & LS2) & (FRM2 & BRK2) & ND2 & IDS2).
        assert (USP2 : bv_unsigned (wz (SP + -32)) = SP + -32).
        { rewrite unsigned_lit by (unfold SP in *; clear - HATL HLOD DEPTH32 SPR AL; lia). reflexivity. }
        rewrite USP2 in STK2.
        assert (AG1 : forall a, gzfp (Lof d LBL) p g a -> m1 (Mem.wa a) = m (Mem.wa a)).
        { intros a Ha. pose proof (gzw_fp_below st LB LBL m d p g a HR Hrep HHEAP Ha) as Hb. apply MU1. cbn [outside].
          assert (HWA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; clear - Hb AH; lia).
          rewrite HWA. split; [clear - Hb HATL HLOD DEPTH32; lia| exact I]. }
        assert (KC : forall A cs, rw_cells psegsUS m A cs -> p <= A -> A + Z.of_nat (cells_size cs) <= p + 248 ->
                       rw_cells psegsUS m1 A cs).
        { intros A cs H HA HB. apply (rw_cells_agree psegsUS m m1 A cs H WM1). intros a Ha. apply AG1. left.
          clear - Ha HA HB; lia. }
        assert (EXFP : forall a, GzOpenS.gz_error_x (Lof d LBL) p g a -> gzfp (Lof d LBL) p g a)
          by (intros a Ha; exact (gzw_errx_fp (Lof d LBL) m p g a Hrep Ha)).
        assert (EXB : forall a, GzOpenS.gz_error_x (Lof d LBL) p g a -> 0 <= a < ATOP)
          by (intros a Ha; exact (gzw_fp_below st LB LBL m d p g a HR Hrep HHEAP (EXFP a Ha))).
         
        assert (CP0 : cpost sp tp LB LBL (fun _ => False) lo m st d m1 LBL fc B).
        { replace (SP + -32) with (bv_unsigned sp - 32) in MU1, ST1, FR1 by (unfold SP; lia).
          exact (GKF.gzk_post_push psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                   GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D 32 m st d LB LBL ra sp tp fc lo B m1 [C8 s2; C8 s1; C8 s0; C8 ra]
                   ltac:(lia) PRE MU1 WM1 MI1 ST1 FR1 eq_refl). }
        assert (FR2 : rw_cells psegsUS m2 (SP + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (GK.gzk_keep_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                   GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (wz (SP + -32)) tp (GzOpenS.gz_error_x (Lof d LBL) p g) lo m1
                   st1 d1 m2 LBL1 fc1 B (SP + -32) _ CP1 USP2); [| exact FR1].
          intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 32) with 32 in Ha. split.
          - intros HX. pose proof (EXB a HX) as HXB'. unfold SP in *. clear - Ha HXB' HATL HLOD DEPTH32. lia.
          - eapply GK.gzk_frame_not_xsys with (D := GZWRITEF_DEPTH_U) (TICKS := GzWriteDS.GZWRITEF_TICKS_D) (k := 32);
              [exact GZ_SCHED_BELOW| lia| exact PRE| unfold SP in *; clear - Ha; lia]. }
        assert (STF2 : stk psegsUS m2 (SP + -32) SP).
        { pose proof (stk_of_rw_cells psegsUS m2 _ _ FR2) as S. cbn [cells_size csize Nat.add] in S.
          replace (SP + -32 + Z.of_nat 32) with SP in S by lia. exact S. }
        assert (CPa : cpost sp tp LB LBL (fun a => False \/ GzOpenS.gz_error_x (Lof d LBL) p g a) lo m st1 d1 m2 LBL1 fc1 B).
        { apply (GK.gzk_inv_extend psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                   GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                   GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D 32 m st d LB LBL ra sp tp fc lo B (fun _ => False)
                   (GzOpenS.gz_error_x (Lof d LBL) p g) st d m1 LBL fc st1 d1 m2 LBL1 fc1).
          - lia.
          - exact PRE.
          - exact CP0.
          - intros a [].
          - intros i _ [].
          - reflexivity.
          - reflexivity.
          - reflexivity.
          - exact CP1.
          - replace (bv_unsigned sp - 32) with (SP + -32) by (unfold SP; lia). exact STF2. }
         
        assert (HPRE2 : cpre GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D m2 st1 d1 LB LBL1 (wz GW_6c) (wz (SP + -32)) tp fc1 lo B).
        { apply (GK.gzk_pre_k psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   rclientS GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                   GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0
                   GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D GZWRITE_DEPTH_U GzWriteDS.GZWRITE_TICKS_D 32 m st d LB LBL ra (wz GW_6c) sp tp
                   fc lo B (fun a => False \/ GzOpenS.gz_error_x (Lof d LBL) p g a) st1 d1 m2 LBL1 fc1).
          - lia.
          - reflexivity.
          - destruct DEPTHW; lia.
          - destruct DEPTHW; lia.
          - rewrite TVW, TVWF; lia.
          - exact PRE.
          - exact CPa.
          - intros a [[]|HX]. exact (gzw_fp_in_blks LB LBL m d p g a Hrep HHEAP (EXFP a HX)).
          - exact ES1.
          - exact EC1.
          - exact EAL.
          - replace (bv_unsigned sp - 32) with (SP + -32) by (unfold SP; lia). exact STK2.
          - unfold GW_6c. vm_compute. reflexivity. }
         
        assert (RH1 : RHEAP st (LB ++ LBL) m1).
        { apply (GZ_RHEAP_FRAME st (LB ++ LBL) m m1 HR WM1). intros x Hx. apply MU1. cbn [outside].
          split; [unfold SP in *; clear - Hx HATL HLOD DEPTH32; lia| exact I]. }
        assert (HMAP : forall b, In b (gz_blks g1) -> Lof d1 LBL1 b = Lof d LBL b).
        { intros b Hb. exact (GzFpKeepP.gzmap_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d d1 LB LBL LBL1 st1 m2 g None b
                                HL LR2 RH2 HHEAP HEAP2 LK1 LKP Hb). }
        assert (WH2 : whandle m2 d1 LBL1 p g1).
        { unfold GW.gz_whandle. split; [rewrite FMD; exact EM|]. split; [exact REP2|]. split; [rewrite FHV; exact HAV|].
          split; [| exact HEAP2].
          split; [exact W1|]. intros SZ1. rewrite FSZ in SZ1. destruct (HNX SZ1) as (b & s0' & k0 & Hin & Hk0 & C136).
          exists b, s0', k0. split; [rewrite FIN; exact Hin|].
          assert (Hb1 : In b (gz_blks g1)).
          { change (gz_blks g1) with (gz_self g1 :: gz_owned g1). right. apply (in_owned_in g1 b s0'). rewrite FIN. exact Hin. }
          split; [rewrite (HMAP b Hb1); exact Hk0|].
          rewrite FNX.
          apply (GK.gzk_keep_blk psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                   GZ_RPRES_BLK GZ_HEAP_APART_XSYS st LB LBL (wz (SP + -32)) tp (GzOpenS.gz_error_x (Lof d LBL) p g) lo m1 st1
                   d1 m2 LBL1 fc1 B (p + 136) _ CP1 RH1 HTP).
          - intros a Ha. cbn [cells_size csize c8] in Ha. change (Z.of_nat 8) with 8 in Ha. split.
            + apply (gzw_fp_in_blks LB LBL m d p g a Hrep HHEAP). left. clear - Ha; lia.
            + apply (gzw_errx_not_state (Lof d LBL) m p g a Hrep); clear - Ha; lia.
          - exact (KC _ _ C136 ltac:(lia) ltac:(cbn [cells_size csize c8]; lia)). }
        pose proof (SysCellsP.sys_cells_wf psegsUS AddrUS.d_fabsent m2 _ SC2) as SWd1.
        assert (RP58 : ret_pc (wz GW_58) = wz GW_58).
        { apply ret_pc_even; unfold GW_58; [split|]; vm_compute; first [discriminate | reflexivity]. }
        rewrite RP58.
        assert (UP : bv_unsigned (wz p) = p) by (rewrite unsigned_lit by (clear - PB AH; lia); reflexivity).
        assert (FPK : forall a, gzfp (Lof d1 LBL1) p g1 a -> gzfp (Lof d LBL) p g a)
          by (intros a HF; exact (GzFpKeepP.gzfp_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d d1 LB LBL LBL1 st1 m2 p g None a
                                    HL LR2 RH2 HHEAP HEAP2 LK1 LKP HF)).
         
        unfold M2.
        destruct (Z.leb_spec 2147483648 len) as [LEN|LEN].
        {  
          replace (2147483648 <=? len) with true by (symmetry; apply Z.leb_le; exact LEN).
          cbv beta iota.
          assert (A2 : a2 = wz (len + (2 ^ 64 - 2 ^ 32))).
          { rewrite <- (Z_to_bv_bv_unsigned a2), Ha2. unfold GW.sext32u.
            rewrite (proj2 (Z.ltb_ge len (2 ^ 31)) ltac:(lia)). reflexivity. }
          subst a2.
           
          assert (REQ : forall s, Some GzWrite_m.MSG_INTLEN = Some s ->
                          forall b, ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g1 s))).
          { intros s Es b. injection Es as <-. pose proof W1 as (_ & _ & _ & PC1). fold g1 in PC1.
            unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1.
            apply GzWriteRunPf.req_okT_of_bool. unfold gz_msg_size. rewrite gzw_msg_len.
            apply andb_true_intro. split; apply Z.leb_le; clear - PC1; lia. }
          pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) (gz_blks g1)
                        (proj1 (proj2 W1)) (Permutation_refl _) REQ) as RL3.
          destruct (RL3 (ZHooksS.gs0 d1) SWd1) as (a3g & gh3 & es3 & E3 & LG3 & SC3x & CF3x & EV3 & TK3 & NT3 & _ & _ & SW3
                                                   & HR3).
          pose (Q3 := fun (r : gzst * DS) (s3' : PState) (ms3 : machine_state) =>
            loc_error_postD (wz GW_84) (wz (SP + -32)) gp tp (wz p) a1 (wz (len + (2 ^ 64 - 2 ^ 32))) s3 s4 s5 s6 s7 s8 s9 s10
              s11 F1 fc1 LB LBL1 lo B p g1 (Lof d1 LBL1) m2 d1 r s3' ms3
            /\ (fst r = a3g /\ DState.d_sched32 (snd r) = DState.d_sched32 d1 /\ DState.d_cfg (snd r) = DState.d_cfg d1
                /\ DState.d_alloc_n (snd r) = ZHooksS.gs_tick gh3)
            /\ (forall x e, ZHooksD.blk_lookup x (DState.d_blocks (snd r)) = Some e ->
                  ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e \/ DState.d_alloc_n d1 <= Z.of_N x)).
          refine (GLS.gzl_seq raw_malloc raw_free psegsUS gzst (Z * gzst) ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
                    (fun g2 _ => ZIface.sret (0, g2)) d1 1 1 0 0 (gz_blks g1)
                    (fun g2 kept => Permutation (gz_blks g2) kept
                                    /\ exists alloc, g2 = gz_error_m g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) alloc)
                    (fun g2 => gz_blks g2) (fun _ _ _ => True) st1 Q3 _ _ SWd1 RL3 _ _ _ _).
          - intros g2 kept _. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
          - intros g2. apply GzRunFacts.gz_lfr_ret.
          -  
            pose (Pc3 := fun ms' : machine_state =>
                    ms' = MS (mkR (wz GW_84) (wz (SP + -32)) gp tp u0 u1 u2 (wz p) a1 (wz p) (wz (-3))
                                  (wz AddrUS.a_gzwrite_1) ua3 ua4 ua5 ua6 ua7 (wz (len + (2 ^ 64 - 2 ^ 32))) s3 s4 s5 s6 s7 s8 s9
                                  s10 s11 u3 u4 u5 u6)
                             F1 (wz AddrUS.f_gz_error) fc1 None m2 (seg_rom psegsUS)).
            apply (implM_evt psegsUS _ st1 Q3 Pc3).
            { apply (gw_lenneg _ (len + (2 ^ 64 - 2 ^ 32)) m2 F1 fc1 (wz GW_58) (wz (SP + -32)) gp tp u0 u1 u2 (wz p) a1 ua0
                       ua1 ua2 ua3 ua4 ua5 ua6 ua7 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 ltac:(clear - LEN Hlen; lia)).
              apply evt_done. reflexivity. }
            intros ms' ->.
            assert (HPRE3 : cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m2 st1 d1 LB LBL1 (wz GW_84) (wz (SP + -32)) tp fc1 lo B).
            { apply (GK.gzk_pre_k psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0
                       GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0
                       GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D GZERROR_STACK_S GzOpenS.GZERROR_TICKS 32 m st d LB LBL ra
                       (wz GW_84) sp tp fc lo B (fun a => False \/ GzOpenS.gz_error_x (Lof d LBL) p g a) st1 d1 m2 LBL1 fc1).
              - lia.
              - reflexivity.
              - destruct DEPTHE; lia.
              - destruct DEPTHE; lia.
              - unfold GzOpenS.GZERROR_TICKS; rewrite TVWF; lia.
              - exact PRE.
              - exact CPa.
              - intros a [[]|HX]. exact (gzw_fp_in_blks LB LBL m d p g a Hrep HHEAP (EXFP a HX)).
              - exact ES1.
              - exact EC1.
              - exact EAL.
              - replace (bv_unsigned sp - 32) with (SP + -32) by (unfold SP; lia). exact STK2.
              - unfold GW_84. vm_compute. reflexivity. }
            pose proof (ro_bytes_b_sound psegsUS _ _ gzw_msg_ro) as RO1.
            pose proof (ro_bytes_b_sound psegsUS _ _ gzw_slack_ro) as RO2. rewrite gzw_msg_len in RO2.
            assert (UAM : bv_unsigned (wz AddrUS.a_gzwrite_1) = AddrUS.a_gzwrite_1)
              by (rewrite unsigned_lit by lia; reflexivity).
            assert (MSGF : GzOpenS.cstr psegsUS str_out m2 (bv_unsigned (wz AddrUS.a_gzwrite_1)) GzWrite_m.MSG_INTLEN
                           /\ 0 < bv_unsigned (wz AddrUS.a_gzwrite_1) /\ Z.of_nat (length GzWrite_m.MSG_INTLEN) <= 40
                           /\ exists slack : list byte,
                                loc_msg_slack m2 (bv_unsigned (wz AddrUS.a_gzwrite_1)) GzWrite_m.MSG_INTLEN slack
                                /\ loc_kept_ro (LB ++ LBL1) (wz (SP + -32)) tp (bv_unsigned (wz AddrUS.a_gzwrite_1))
                                     (Z.of_nat (length GzWrite_m.MSG_INTLEN) + 1 + Z.of_nat (length slack))
                                /\ loc_msg_avoids_x (Lof d1 LBL1) p g1 (bv_unsigned (wz AddrUS.a_gzwrite_1))
                                     (Z.of_nat (length GzWrite_m.MSG_INTLEN) + 1 + Z.of_nat (length slack))
                                /\ bv_unsigned (wz AddrUS.a_gzwrite_1) + Z.of_nat (length GzWrite_m.MSG_INTLEN) + 1
                                   + Z.of_nat (length slack) <= 2 ^ 47).
            { pose proof gzw_msg_lo47 as LO47.
              rewrite UAM, gzw_msg_len. split; [| split; [lia| split; [lia|]]].
              - unfold GzOpenS.cstr, GC.cstr_at. split; [| split; [exact gzw_msg_chars|]].
                + apply (ro_bytes_at psegsUS m2 _ _ MI2); [lia| | exact RO1].
                  rewrite DRA.zbytes_length, length_app, Nat2Z.inj_add, gzw_msg_len. cbn [length]. lia.
                + rewrite gzw_msg_len. apply GZ_STR_OUT_RO; [lia|]. intros x Hx. apply gzw_msg_roaddr. lia.
              - exists gzw_slack. split; [| split; [| split]].
                + unfold loc_msg_slack. rewrite gzw_msg_len. split.
                  * apply (ro_bytes_at psegsUS m2 _ _ MI2); [lia| rewrite gzw_slack_len; lia| exact RO2].
                  * rewrite gzw_slack_len. pose proof (Z.mod_pos_bound (- (AddrUS.a_gzwrite_1 + 36 + 1)) 8 ltac:(lia)). lia.
                + intros x Hx. right. apply gzw_msg_roaddr. rewrite gzw_slack_len in Hx. lia.
                +  
                  intros x Hx HX. rewrite gzw_slack_len in Hx.
                  pose proof (gzw_msg_roaddr x ltac:(clear - Hx; lia)) as RO.
                  destruct HX as [HX|[HX|(b & HF & _)]].
                  * rewrite (gzw_state_not_ro (Lof d1 LBL1) m2 p g1 x REP2 MI2 ltac:(clear - HX; lia)) in RO. discriminate RO.
                  * rewrite (gzw_state_not_ro (Lof d1 LBL1) m2 p g1 x REP2 MI2 ltac:(clear - HX; lia)) in RO. discriminate RO.
                  * cbn in HF. discriminate HF.
                + rewrite gzw_slack_len. clear - LO47. lia. }
            assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d1) (gz_blks g1) [] (rev (ZHooksS.gs_log gh3))).
            { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
            assert (TB3 : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
            { rewrite LG3, app_nil_r, rev_involutive, EAL. rewrite TVWF in HANT. clear - HANT NT3. lia. }
            eapply implM_mono.
            { exact (GLS.gzl_implM_leaves psegsUS gzst
                       (GzOpenS.gz_error_z g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN)) d1 st1 _ _ _
                       (GLS.gzl_implM_leaves psegsUS gzst
                          (GzOpenS.gz_error_z g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN)) d1 st1 _ _ _
                          (GZE (wz GW_84) (wz (SP + -32)) gp tp u0 u1 u2 (wz p) a1 (wz p) (wz (-3)) (wz AddrUS.a_gzwrite_1)
                               ua3 ua4 ua5 ua6 ua7 (wz (len + (2 ^ 64 - 2 ^ 32))) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                               F1 fc1 m2 st1 d1 LB LBL1 p g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) lo B
                               UP Hptr ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, GzWrite_m.ZW_DATA_ERROR; lia)
                               MSGF (proj2 (proj2 (proj2 W1))) REP2 HEAP2 HPRE3)
                          (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                             (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
                             d1 a3g gh3 E3))
                       (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                          (fun hk => GzErrorS.gz_error_h hk g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN))
                          d1 a3g gh3 (gz_blks g1) E3 EV3' ltac:(rewrite EAL; clear - HAN0; lia) TB3 ND2)). }
            intros r s' ms'' [[HQ HLV] HFR]. split; [exact HQ|].
            destruct HLV as (LV1 & LV2 & LV3 & LV4 & _). split; [| exact HFR].
            split; [exact LV1|]. split; [exact LV2|]. split; [exact LV3| exact LV4].
          -  
            intros a3x d3 st3 ms3 ((F3 & fc3 & _ & (POST3 & LKP3)) & (LA3 & LS3x & LC3x & LAL3) & FRS3).
            cbn [fst snd] in LA3, LS3x, LC3x, LAL3, FRS3, LKP3. subst a3x.
            unfold loc_error_post in POST3.
            destruct POST3 as (v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5 & v6 & m3 & LBL3
                               & -> & CP3 & BK3 & LK3 & REP3 & HEAP3).
            pose proof CP3 as CP3'.
            destruct CP3' as ((MI3 & STK3 & _ & RH3 & LR3 & _ & _ & _ & _ & _) & _ & _ & _).
            rewrite USP2 in STK3.
            apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (0, a3g) d3 st3 _ _)).
            apply implM_ret.
            assert (RP84 : ret_pc (wz GW_84) = wz GW_84).
            { apply ret_pc_even; unfold GW_84; [split|]; vm_compute; first [discriminate | reflexivity]. }
            rewrite RP84.
            assert (EXFP2 : forall a, GzOpenS.gz_error_x (Lof d1 LBL1) p g1 a -> gzfp (Lof d LBL) p g a)
              by (intros a HX; exact (FPK a (gzw_errx_fp (Lof d1 LBL1) m2 p g1 a REP2 HX))).
            assert (FR3 : rw_cells psegsUS m3 (SP + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
            { apply (GK.gzk_keep_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                       GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL1 (wz (SP + -32)) tp (GzOpenS.gz_error_x (Lof d1 LBL1) p g1) lo
                       m2 st3 d3 m3 LBL3 fc3 B (SP + -32) _ CP3 USP2); [| exact FR2].
              intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 32) with 32 in Ha. split.
              - intros HX. pose proof (gzw_fp_below st LB LBL m d p g a HR Hrep HHEAP (EXFP2 a HX)) as HB'.
                unfold SP in *. clear - Ha HB' HATL HLOD DEPTH32. lia.
              - eapply GK.gzk_frame_not_xsys with (D := GZWRITEF_DEPTH_U) (TICKS := GzWriteDS.GZWRITEF_TICKS_D) (k := 32);
                  [exact GZ_SCHED_BELOW| lia| exact PRE| unfold SP in *; clear - Ha; lia]. }
            assert (STF3 : stk psegsUS m3 (SP + -32) SP).
            { pose proof (stk_of_rw_cells psegsUS m3 _ _ FR3) as S. cbn [cells_size csize Nat.add] in S.
              replace (SP + -32 + Z.of_nat 32) with SP in S by lia. exact S. }
            apply (gw_ret0 _ m3 F3 fc3 (wz GW_84) (wz (SP + -32)) gp tp v0 v1 v2 (wz p) a1 va0 va1 va2 va3 va4 va5 va6 va7
                     (wz (len + (2 ^ 64 - 2 ^ 32))) s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6).
            apply (gw_epi _ SP lo 0 ra s0 s1 s2 m3 F3 fc3 (wz GW_84) gp tp v0 v1 v2 (wz p) a1 va1 va2 va3 va4 va5 va6 va7
                     (wz (len + (2 ^ 64 - 2 ^ 32))) s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 ltac:(lia) MI3 STK3
                     ltac:(unfold SP in *; clear - HLOD DEPTH32; lia) FR3).
            intros _. apply evt_done.
            replace (wz SP) with sp by (unfold SP; symmetry; apply Z_to_bv_bv_unsigned).
            assert (CPc : cpost sp tp LB LBL
                            (fun a => (False \/ GzOpenS.gz_error_x (Lof d LBL) p g a) \/ GzOpenS.gz_error_x (Lof d1 LBL1) p g1 a)
                            lo m st3 d3 m3 LBL3 fc3 B).
            { apply (GK.gzk_inv_extend psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                       prelro0S rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                       GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                       GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D 32 m st d LB LBL ra sp tp fc lo B
                       (fun a => False \/ GzOpenS.gz_error_x (Lof d LBL) p g a) (GzOpenS.gz_error_x (Lof d1 LBL1) p g1)
                       st1 d1 m2 LBL1 fc1 st3 d3 m3 LBL3 fc3).
              - lia.
              - exact PRE.
              - exact CPa.
              - intros a [[]|HX]. exact (gzw_fp_in_blks LB LBL m d p g a Hrep HHEAP (EXFP a HX)).
              - intros i Hi [[]|HX].
                pose proof (gzw_fp_in_blks LB LBL m d p g _ Hrep HHEAP (EXFP _ HX)) as HB'.
                apply (GZ_RHEAP_TLS0 st (LB ++ LBL) m _ HR HB'). subst tp. clear - Hi. lia.
              - exact ES1.
              - exact EC1.
              - exact EAL.
              - exact CP3.
              - replace (bv_unsigned sp - 32) with (SP + -32) by (unfold SP; lia). exact STF3. }
            apply (GKF.gzk_wpost psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                     GZ_RPRES_WEAKEN ahandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d 0 a3g d3 st3
                     v0 v1 v2 va1 va2 va3 va4 va5 va6 va7 v3 v4 v5 v6 F3 fc3 m3 LBL3 _ CPc).
            + intros a [[[]|HX]|HX]; [exact (EXFP a HX)| exact (EXFP2 a HX)].
            + intros x e H. destruct (BK1 x e H) as [H1|Hall1].
              * destruct (BK3 x e H1) as [H3|Hall2]; [left; exact H3|]. right. intros k Hk Hid a Ha.
                destruct (LS2 k Hk) as [Hk1|HallX]; [exact (EXFP2 a (Hall2 k Hk1 Hid a Ha))| exact (EXFP a (HallX a Ha))].
              * right. intros k Hk Hid a Ha. exact (EXFP a (Hall1 k Hk Hid a Ha)).
            + apply (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LB LBL LBL1 LBL3 st1 m2
                       HL LR2 RH2 LK1 LK3).
              intros x e H0 H3. destruct (FRS3 x e H3) as [H1|HF]; [exact H1|]. exfalso.
              destruct HIDS as (IDS0 & _). pose proof (GLS.gzl_lookup_in x _ e H0) as Hin.
              rewrite Forall_forall in IDS0. pose proof (IDS0 _ Hin) as Hlt. cbn [fst] in Hlt. rewrite EAL in HF. lia.
            +  
              destruct HR3 as [_ (alloc & EA3)].
              destruct (GzErrorRun.gz_error_m_errmsg g1 GzWrite_m.ZW_DATA_ERROR (Some GzWrite_m.MSG_INTLEN) alloc)
                as (e3 & mm3 & E3m & _ & _).
              assert (W3 : GzWriteRun.gz_wokw a3g)
                by (rewrite EA3; exact (GzErrorRun.gz_error_m_wokw g1 _ _ alloc W1)).
              rewrite EA3, E3m in W3 |- *. rewrite EA3, E3m in REP3, HEAP3.
              split; [| exact HEAP3]. split; [exact REP3|]. split.
              * intros ER. cbn in ER. rewrite ?FMD in ER. rewrite EM in ER. unfold GZ_READ in ER. discriminate ER.
              * intros _. split; [cbn; rewrite ?FHV; exact HAV|]. split; [exact W3|].
                intros SZ3. cbn in SZ3. destruct WH2 as (_ & _ & _ & (_ & NX2) & _).
                destruct (NX2 SZ3) as (b & s0' & k0 & Hin & Hk0 & C136). exists b, s0', k0.
                split; [cbn; exact Hin|].
                split.
                --  
                   pose proof (LOOKUP _ _ _ _ LR2 Hk0) as LK0.
                   assert (NF : gz_msg_freed g1 <> Some b) by (cbn; discriminate).
                   pose proof (LKP3 b _ LK0 NF) as LK3b.
                   pose proof (LK3 b _ k0 LK0 LK3b Hk0) as Ik3.
                   pose proof (NODUP _ _ _ RH3) as NDH. rewrite map_app in NDH. apply NoDup_app_remove_l in NDH.
                   exact (BKEEP _ _ _ _ b k0 LR2 LR3 NDH Hk0 (eq_trans LK3b (eq_sym LK0)) Ik3).
                -- cbn. apply (GK.gzk_keep_blk psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                                 RATPS GZ_RPRES_BLK GZ_HEAP_APART_XSYS st1 LB LBL1 (wz (SP + -32)) tp
                                 (GzOpenS.gz_error_x (Lof d1 LBL1) p g1) lo m2 st3 d3 m3 LBL3 fc3 B (p + 136) _ CP3 RH2 HTP).
                   ++ intros a Ha. cbn [cells_size csize c8] in Ha. change (Z.of_nat 8) with 8 in Ha. split.
                      ** apply (gzw_fp_in_blks LB LBL1 m2 d1 p g1 a REP2 HEAP2). left. clear - Ha; lia.
                      ** apply (gzw_errx_not_state (Lof d1 LBL1) m2 p g1 a REP2); clear - Ha; lia.
                   ++ exact C136. }
        replace (2147483648 <=? len) with false by (symmetry; apply Z.leb_gt; exact LEN).
        cbv beta iota.
        assert (A2 : a2 = wz len).
        { rewrite <- (Z_to_bv_bv_unsigned a2), Ha2. unfold GW.sext32u.
          rewrite (proj2 (Z.ltb_lt len (2 ^ 31)) ltac:(lia)). reflexivity. }
        subst a2.
         
        assert (BUFK : 0 < len -> bytes_at psegsUS m2 buf (zbytes src)
                        /\ GC.gz_str_kept AddrUS.d_fabsent sched_fp rclientS LB (wz (SP + -32)) tp buf len
                        /\ (forall x, buf <= x < buf + len -> ~ gzfp (Lof d1 LBL1) p g1 x)).
        { intros LP. destruct (HWR EM ltac:(clear - LP LEN; lia)) as (BYT & LSRC & FSRC & KEPT & DISJ & B0 & B1).
          pose proof CPa as CPa'. destruct CPa' as ((_ & _ & _ & _ & _ & RPa & _) & _).
          split; [| split].
          - apply (DRA.bytes_at_magree psegsUS
                     (fun a => rclientS (LB ++ LBL) (bv_unsigned sp) a
                               /\ ~ ((False \/ GzOpenS.gz_error_x (Lof d LBL) p g a) \/ GC.gz_xsys AddrUS.d_fabsent sched_fp tp a))
                     m m2 buf (zbytes src)); [| exact BYT|].
            + intros a Ha [HC HX]. exact (GZ_RPRES_CLIENT _ _ _ m m2 a RPa Ha HC HX).
            + intros a Ha. rewrite DRA.zbytes_length, LSRC in Ha. destruct (KEPT a Ha) as [HC HXS]. split; [exact (gzw_rclient_app LB LBL (bv_unsigned sp) a HC)|].
              intros [[[]|HX]|HX]; [exact (DISJ a Ha (EXFP a HX))| exact (HXS HX)].
          - intros x Hx. destruct (KEPT x Hx) as [HC HXS]. split; [| exact HXS]. rewrite USP2.
            apply (GZ_RCLIENT_MONO LB LB (bv_unsigned sp) (SP + -32) x HC ltac:(unfold SP; lia)).
            intros HIN. exact HIN.
          - intros x Hx HF1. apply (DISJ x Hx).
            exact (GzFpKeepP.gzfp_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d d1 LB LBL LBL1 st1 m2 p g None x
                     HL LR2 RH2 HHEAP HEAP2 LK1 LKP HF1). }
         
        assert (RUNW : exists aw ghw,
                   GzWrite_m.gz_write_m (ZHooksS.hooksS ZHooksD.G0) (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0))
                     StrError.strerror_m g1 buf src len (ZHooksS.gs0 d1) = Prog.MRet (aw, ghw)
                   /\ 0 <= fst aw <= len
                   /\ GzRunS.gz_events_ok (DState.d_alloc_n d1) (gz_blks g1) [] (rev (ZHooksS.gs_log ghw))
                   /\ Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log ghw))) <= 8).
        { destruct (Z.eq_dec len 0) as [L0|L0].
          - subst len. exists (0, g1), (ZHooksS.gs0 d1). split; [reflexivity|]. cbn [fst ZHooksS.gs0 ZHooksS.gs_log rev].
            split; [lia|]. split; [exact I| cbn; lia].
          - destruct (HWR EM ltac:(clear - L0 LEN Hlen; lia)) as (BYT & LSRC & FSRC & _).
            destruct (GWRUN g1 buf src len W1 ltac:(clear - L0 LEN Hlen; lia) ltac:(unfold GzWrite_m.zlen; clear - LSRC; lia)
                        FSRC (ZHooksS.gs0 d1) eq_refl SWd1)
              as (aw & ghw & Ew & _ & _ & EVw & _ & NTw & _ & _ & _ & (_ & HB)).
            exists aw, ghw. split; [exact Ew|]. split; [exact HB|]. split; [exact EVw|].
            rewrite GzRunFacts.gz_ntick_rev. exact NTw. }
        destruct RUNW as (aw & ghw & Ew & HBW & EVW & NTW).
         
        pose (Pw := fun ms' : machine_state =>
                      ms' = MS (mkR (wz GW_6c) (wz (SP + -32)) gp tp u0 u1 u2 (wz p) a1 (wz p) a1 (wz len) ua3 ua4 ua5 ua6 ua7
                                    (wz len) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                               F1 (wz AddrUS.f_gz_write) fc1 None m2 (seg_rom psegsUS)).
        apply (implM_evt psegsUS _ st1 _ Pw).
        { apply (gw_len _ len m2 F1 fc1 (wz GW_58) (wz (SP + -32)) gp tp u0 u1 u2 (wz p) a1 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7
                   s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 ltac:(clear - LEN Hlen; lia)).
          apply evt_done. reflexivity. }
        intros ms' ->.
        assert (ULN : bv_unsigned (wz len) = len) by (rewrite unsigned_lit by (clear - Hlen; lia); reflexivity).
        assert (GZWc : implM psegsUS (GW.gz_write_z g1 buf src len d1) st1
                         (GW.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS whandle
                            (wz GW_6c) (wz (SP + -32)) gp tp (wz p) a1 (wz len) s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m2
                            g1 d1)
                         (MS (mkR (wz GW_6c) (wz (SP + -32)) gp tp u0 u1 u2 (wz p) a1 (wz p) a1 (wz len) ua3 ua4 ua5 ua6 ua7
                                  (wz len) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
                             F1 (wz AddrUS.f_gz_write) fc1 None m2 (seg_rom psegsUS))).
        { destruct (Z.eq_dec len 0) as [L0|L0].
          - subst len. change (GW.gz_write_z g1 buf src 0 d1) with (GW.gz_write_z g1 buf [] 0 d1).
            apply (GZW (wz GW_6c) (wz (SP + -32)) gp tp u0 u1 u2 (wz p) a1 (wz p) a1 (wz 0) ua3 ua4 ua5 ua6 ua7 (wz 0)
                     s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m2 st1 d1 LB LBL1 p g1 buf 0 [] lo B
                     UP Hptr Ha1 ULN ltac:(lia) WH2 ltac:(lia) ltac:(lia) ltac:(lia)).
            + pose proof (bv_unsigned_in_range _ a1) as AR. unfold bv_modulus in AR. rewrite Ha1 in AR.
              split; [lia|]. split; [cbn; lia| intros i Hi; cbn in Hi; lia].
            + reflexivity.
            + constructor.
            + intros x Hx. lia.
            + intros x Hx. lia.
            + exact HPRE2.
          - destruct (HWR EM ltac:(clear - L0 LEN Hlen; lia)) as (_ & LSRC & FSRC & _ & _ & B0 & B1).
            destruct (BUFK ltac:(clear - L0 Hlen; lia)) as (BYT2 & KEPT2 & DISJ2).
            destruct (HBND EM ltac:(clear - L0 LEN Hlen; lia)) as (POSB & LOWU).
            apply (GZW (wz GW_6c) (wz (SP + -32)) gp tp u0 u1 u2 (wz p) a1 (wz p) a1 (wz len) ua3 ua4 ua5 ua6 ua7 (wz len)
                     s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m2 st1 d1 LB LBL1 p g1 buf len src lo B
                     UP Hptr Ha1 ULN ltac:(clear - LEN Hlen; lia) WH2).
            + intros _. unfold GzBoundS.gz_lowU in *. rewrite FSK, FPS, FHV. exact LOWU.
            + intros _. rewrite FPS, FSK, FHV. exact POSB.
            + intros _. exact (conj B0 B1).
            + exact BYT2.
            + exact LSRC.
            + exact FSRC.
            + exact KEPT2.
            + exact DISJ2.
            + exact HPRE2. }
         
        eapply GLS.gzl_post_evt.
        { exact (GLS.gzl_implM_leaves psegsUS (Z * gzst) (GW.gz_write_z g1 buf src len) d1 st1 _ _ _
                   (GLS.gzl_implM_leaves psegsUS (Z * gzst) (GW.gz_write_z g1 buf src len) d1 st1 _ _ _ GZWc
                      (GLS.gzl_lift_leaves raw_malloc raw_free (Z * gzst) ZHooksD.G0
                         (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 buf src len)
                         d1 aw ghw Ew))
                   (GLS.gzl_fresh raw_malloc raw_free (Z * gzst) ZHooksD.G0
                      (fun hk => GzWrite_m.gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 buf src len)
                      d1 aw ghw (gz_blks g1) Ew EVW ltac:(rewrite EAL; clear - HAN0; lia)
                      ltac:(rewrite EAL; rewrite TVWF in HANT; clear - HANT NTW; lia) ND2)). }
        intros [[rr g3] d3] st3 ms3 [[HQw (EW & _)] FRS].
        cbn [fst snd] in EW, FRS. subst aw. cbn [fst] in HBW.
        unfold GW.gz_w_post in HQw.
        destruct HQw as (w0 & w1 & w2 & wa1 & wa2 & wa3 & wa4 & wa5 & wa6 & wa7 & w3 & w4 & w5 & w6 & F3 & fc3 & m3 & LBL3
                         & -> & CP2 & BK2 & LK2 & WH3).
        pose proof CP2 as CP2'. destruct CP2' as ((MI3 & STK3 & _ & RH3 & LR3 & RP3 & _ & _ & _ & LS3) & _ & ND3 & _).
        rewrite USP2 in STK3.
        assert (FR3 : rw_cells psegsUS m3 (SP + -32) [C8 s2; C8 s1; C8 s0; C8 ra]).
        { apply (GK.gzk_keep_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                   GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL1 (wz (SP + -32)) tp (gzfp (Lof d1 LBL1) p g1) lo m2 st3 d3 m3 LBL3
                   fc3 B (SP + -32) _ CP2 USP2); [| exact FR2].
          intros a Ha. cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 32) with 32 in Ha. split.
          - intros HF. pose proof (gzw_fp_below st LB LBL m d p g a HR Hrep HHEAP (FPK a HF)) as HB'.
            unfold SP in *. clear - Ha HB' HATL HLOD DEPTH32. lia.
          - eapply GK.gzk_frame_not_xsys with (D := GZWRITEF_DEPTH_U) (TICKS := GzWriteDS.GZWRITEF_TICKS_D) (k := 32);
              [exact GZ_SCHED_BELOW| lia| exact PRE| unfold SP in *; clear - Ha; lia]. }
        assert (STF3 : stk psegsUS m3 (SP + -32) SP).
        { pose proof (stk_of_rw_cells psegsUS m3 _ _ FR3) as S. cbn [cells_size csize Nat.add] in S.
          replace (SP + -32 + Z.of_nat 32) with SP in S by lia. exact S. }
        assert (RP6c : ret_pc (wz GW_6c) = wz GW_6c).
        { apply ret_pc_even; unfold GW_6c; [split|]; vm_compute; first [discriminate | reflexivity]. }
        rewrite RP6c.
        apply (gw_aw _ m3 F3 fc3 (wz GW_6c) (wz (SP + -32)) gp tp w0 w1 w2 (wz p) a1 (wz rr) wa1 wa2 wa3 wa4 wa5 wa6 wa7
                 (wz len) s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6).
        apply (gw_epi _ SP lo rr ra s0 s1 s2 m3 F3 fc3 (wz GW_6c) gp tp w0 w1 w2 (wz p) a1 wa1 wa2 wa3 wa4 wa5 wa6 wa7
                 (wz len) s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 ltac:(clear - HBW LEN; lia) MI3 STK3
                 ltac:(unfold SP in *; clear - HLOD DEPTH32; lia) FR3).
        intros _. apply evt_done.
        replace (wz SP) with sp by (unfold SP; symmetry; apply Z_to_bv_bv_unsigned).
         
        assert (CPb : cpost sp tp LB LBL (fun a => (False \/ GzOpenS.gz_error_x (Lof d LBL) p g a) \/ gzfp (Lof d1 LBL1) p g1 a)
                        lo m st3 d3 m3 LBL3 fc3 B).
        { apply (GK.gzk_inv_extend psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                   GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                   GZWRITEF_DEPTH_U GzWriteDS.GZWRITEF_TICKS_D 32 m st d LB LBL ra sp tp fc lo B
                   (fun a => False \/ GzOpenS.gz_error_x (Lof d LBL) p g a) (gzfp (Lof d1 LBL1) p g1) st1 d1 m2 LBL1 fc1
                   st3 d3 m3 LBL3 fc3).
          - lia.
          - exact PRE.
          - exact CPa.
          - intros a [[]|HX]. exact (gzw_fp_in_blks LB LBL m d p g a Hrep HHEAP (EXFP a HX)).
          - intros i Hi [[]|HX].
            pose proof (gzw_fp_in_blks LB LBL m d p g _ Hrep HHEAP (EXFP _ HX)) as HB'.
            apply (GZ_RHEAP_TLS0 st (LB ++ LBL) m _ HR HB'). subst tp. clear - Hi. lia.
          - exact ES1.
          - exact EC1.
          - exact EAL.
          - exact CP2.
          - replace (bv_unsigned sp - 32) with (SP + -32) by (unfold SP; lia). exact STF3. }
        apply (GKF.gzk_wpost psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                 ahandle ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d rr g3 d3 st3
                 w0 w1 w2 wa1 wa2 wa3 wa4 wa5 wa6 wa7 w3 w4 w5 w6 F3 fc3 m3 LBL3 _ CPb).
        *  
          intros a [[[]|HX]|HF]; [exact (EXFP a HX)| exact (FPK a HF)].
        *  
          intros x e H. destruct (BK1 x e H) as [H1|Hall1].
          -- destruct (BK2 x e H1) as [H3|Hall2]; [left; exact H3|]. right. intros k Hk Hid a Ha.
             destruct (LS2 k Hk) as [Hk1|HallX]; [exact (FPK a (Hall2 k Hk1 Hid a Ha))| exact (EXFP a (HallX a Ha))].
          -- right. intros k Hk Hid a Ha. exact (EXFP a (Hall1 k Hk Hid a Ha)).
        *  
          apply (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS BKEEP NODUP d d1 d3 LB LBL LBL1 LBL3 st1 m2
                   HL LR2 RH2 LK1 LK2).
          intros x e H0 H3. destruct (FRS x e H3) as [H1|HF]; [exact H1|]. exfalso.
          destruct HIDS as (IDS0 & _). pose proof (GLS.gzl_lookup_in x _ e H0) as Hin.
          rewrite Forall_forall in IDS0. pose proof (IDS0 _ Hin) as Hlt. cbn [fst] in Hlt. rewrite EAL in HF. lia.
        *  
          destruct WH3 as (M3 & R3 & HV3 & WI3 & HH3). split; [| exact HH3].
          split; [exact R3|]. split.
          -- intros ER. rewrite M3 in ER. unfold GZ_READ, GZ_WRITE in ER. discriminate ER.
          -- intros _. split; [exact HV3| exact WI3].
  Qed.
End GzwriteProofU.

 
Section GzwriteProofUTop.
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
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.

  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GDS.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis FRH : GZ_RHINV_FRAME psegsUS gz_rhinv.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GDS.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GDS.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RCLIENT_MONO : GC.GZ_RCLIENT_MONO rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis LOOKUP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis NODUP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis BKEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
   
  Hypothesis DEPTHE : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 32 <= GzWriteDSU.GZWRITEF_DEPTH_U.
   
  Hypothesis GZW : @GzWriteSUc.gz_write_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                     rclientS gz_defrep gz_infrep.
   
  Hypothesis GZE : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                     rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.

  Theorem gzwrite_proofU :
    @GzWriteSUw.gzwrite_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
      gz_defrep gz_infrep gz_rhinv.
  Proof using BKEEP BMAP_IN DEPTHE FDH FIH FRH GZE GZW GZ_HEAP_APART_XSYS GZ_PRELRO_FRAME GZ_PRELRO_RPRES
    GZ_RAUXV_FRAME GZ_RCLIENT_ABOVE GZ_RCLIENT_MONO GZ_RHEAP_BELOW GZ_RHEAP_FRAME GZ_RHEAP_TLS0 GZ_RPRES_BLK
    GZ_RPRES_CLIENT GZ_RPRES_LIST GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW GZ_SCHED_FRAME
    GZ_STR_OUT_RO GZ_TLS_CLIENT LOOKUP NODUP TLSB0.
    pose proof GZW as GZW'. unfold GzWriteSUc.gz_write_stmtU in GZW'.
    eapply gzwrite_proofU_loc with (GZ_OFF_MAX := GZ_OFF_MAX) (GZWRITEF_DEPTH_U := GzWriteDSU.GZWRITEF_DEPTH_U)
      (str_out := str_out) (GZERROR_STACK_S := GZERROR_STACK_S) (GZWRITE_DEPTH_U := GzWriteDSU.GZWRITE_DEPTH_U).
    all: try eassumption.
    all: first [ exact GZE
               | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWritePf.gz_write_run
               | apply Z.leb_le; vm_compute; reflexivity
               | split; apply Z.leb_le; vm_compute; reflexivity
               | unfold loc_write_stmtU; intros; eapply GZW'; first [ eassumption | lia ] ].
  Qed.
End GzwriteProofUTop.
