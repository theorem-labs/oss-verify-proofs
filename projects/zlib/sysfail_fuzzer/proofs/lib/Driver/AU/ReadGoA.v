(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU TrampSysStmt3SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP ReadKitP F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import WriteKitA ReadKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteCaseP ReadGoP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section RtA.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Local Notation wk_ctx := (WriteKitA.wk_ctx RNG).
Local Notation wk_win := (WriteKitA.wk_win RNG).
Local Notation read_rest_A := (ReadKitA.read_rest_A RNG).
Local Notation read_tailA := (ReadKitA.read_tailA RNG RIMG).
Local Notation read_copyA := (ReadKitA.read_copyA RNG RIMG).

 
Local Ltac wk_shz_close m MU CTX :=
  let ICP := fresh "ICP" in let SZF := fresh "SZF" in let S47E := fresh "S47E" in let AME := fresh "AME" in
  let HMLu := fresh "HMLu" in
  pose proof CTX as (ICP & SZF & S47E & _ & AME); pose proof ICP as (_ & _ & _ & HMLu & _);
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HMLu; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AME;
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZF |- *;
  lazymatch type of MU with munch ?W m ?m1 =>
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W m m1 _ _ _ _ _ _ SZF MU);
    [ lia | lia | lia
    | let x := fresh "x" in let Hx := fresh "Hx" in
      intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
      repeat split; try exact I; lia ]
  end.

 
Lemma read_finA : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L mm m2 lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> - 2 ^ 63 <= d_off d ->
  0 <= m2 < 2 ^ 63 -> mm = (if m2 <? MAX_RW_COUNT then m2 else MAX_RW_COUNT) -> mm <= L -> L <= MAX_RW_COUNT ->
  (1 <= mm -> 0 <= d_off d) -> d_off d + mm < 2 ^ 63 ->
  (bv_unsigned buf <> 0 \/ m2 = 0) ->
  (bv_unsigned buf <> 0 -> rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk]) ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0 ->
     (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  wk_ctx 48 m sp tp lo ->
  (bv_unsigned buf <> 0 -> buf_asanA m RNG (bv_unsigned buf) L) ->
  (bv_unsigned buf <> 0 -> buf_rt_apartA (bv_unsigned buf) L) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m mm (bv_unsigned errv) (file_copy_out s (d_off d) mm)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + mm))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) (Z_to_bv 64 m2)
               a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 mm)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x1d0))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HD0 HM2 HWE HML HLM HPOS HDK HB BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SEPB CTX BAS RTAC RSTK RERR.
  lstep. if_cases KZ; zify_cond KZ.
  -  
    try rewrite (land_ones_id m2 ltac:(lia)) in KZ.
    assert (M0 : mm = 0) by (rewrite HWE; destruct (Z.ltb_spec m2 MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia).
    clear HWE. subst mm. rewrite fco_zero.
    lstep. lstep.
    eapply read_tailA with (bs := []) (L := L) (junk := junk).
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact SC | exact ERR | exact ST | exact LO | exact FR | exact MI | exact SEP1
               | exact SEP2 | exact SEP3 | idtac].
    all: try (cbn [length]; lia).
    all: try lia.
    all: try (intro HB'; cbn [length map skipn]; rewrite Nat.sub_0_r; apply buf_nil_splitA; exact (BUF HB')).
    all: try exact SEPB.
  -  
    try rewrite (land_ones_id m2 ltac:(lia)) in KZ.
    assert (BN : bv_unsigned buf <> 0) by (destruct HB as [HB | HB]; [exact HB | exfalso; lia]).
    assert (M1 : 1 <= mm) by (rewrite HWE; destruct (Z.ltb_spec m2 MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia).
    destruct (SEPB BN) as (SB1 & SB2 & SB3).
    assert (WB : wk_win m (bv_unsigned buf) L) by (destruct (BAS BN) as [Z0 | W]; [exfalso; lia | exact W]).
    pose proof (RTAC BN) as RTAP.
    eapply read_copyA.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact (BUF BN) | exact SC | exact ERR | exact ST | exact LO | exact FR | exact MI
               | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2 | exact SB3 | (apply HPOS; lia) | lia].
Qed.

 
Lemma read_at_298A : forall ra sp gp tp t0 t1 t2 s1 s2 a2 a3 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L mm k0 lo : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d -> 2 <= mm <= L -> L <= MAX_RW_COUNT -> d_off d + mm < 2 ^ 63 ->
  0 <= k0 < 2 ^ 63 ->
  rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  wk_ctx 48 m sp tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let k := short_fix mm k0 in
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 (Z_to_bv 64 (mm + -1)) (Z_to_bv 64 (d_off d))
               a2 a3 a4 a5 a6 a7 s2 (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 k0)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x298))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros FIN DS HD HM HLM HDK HK0 BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR k.
  unfold MAX_RW_COUNT in HLM.
  assert (E1 : k0 + Z.b2z (k0 <? 1) = if k0 <? 1 then 1 else k0) by (destruct (Z.ltb_spec k0 1); cbn [Z.b2z]; lia).
  assert (R1 : 1 <= (if k0 <? 1 then 1 else k0) < 2 ^ 63) by (destruct (Z.ltb_spec k0 1); lia).
  assert (KR : 1 <= k <= mm - 1).
  { unfold k, short_fix. cbv zeta.
    destruct (Z.ltb_spec k0 1); [destruct (Z.gtb_spec 1 (mm - 1)) | destruct (Z.gtb_spec k0 (mm - 1))]; lia. }
  lstep. lstep. lstep. rewrite E1. if_cases KM; zify_cond KM.
  -  
    try rewrite E1 in KM. try rewrite (land_ones_id (if k0 <? 1 then 1 else k0) ltac:(lia)) in KM.
    try rewrite (land_ones_id (mm + -1) ltac:(lia)) in KM.
    assert (EK : (if k0 <? 1 then 1 else k0) = k)
      by (unfold k, short_fix; replace ((if k0 <? 1 then 1 else k0) >? mm - 1) with false
            by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia); reflexivity).
    rewrite EK.
    eapply read_copyA.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact BUF | exact SC | exact ERR | exact ST | exact LO | exact FR | exact MI
               | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2 | exact SB3 | (unfold MAX_RW_COUNT; lia)].
  -  
    try rewrite E1 in KM. try rewrite (land_ones_id (if k0 <? 1 then 1 else k0) ltac:(lia)) in KM.
    try rewrite (land_ones_id (mm + -1) ltac:(lia)) in KM.
    lstep. lstep.
    assert (EK : mm + -1 = k)
      by (unfold k, short_fix; destruct (Z.gtb_spec (if k0 <? 1 then 1 else k0) (mm - 1)); lia).
    rewrite EK.
    eapply read_copyA.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact BUF | exact SC | exact ERR | exact ST | exact LO | exact FR | exact MI
               | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2 | exact SB3 | (unfold MAX_RW_COUNT; lia)].
Qed.

 
Lemma read_tabk_0_10A : forall ra sp gp tp t0 t1 t2 s1 s2 a2 a3 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L mm lo idx : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  0 <= idx <= 10 ->
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d -> 2 <= mm <= L -> L <= MAX_RW_COUNT -> d_off d + mm < 2 ^ 63 ->
  rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  wk_ctx 48 m sp tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let k := short_fix mm (nthz short_tab idx) in
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 (Z_to_bv 64 (mm + -1)) (Z_to_bv 64 (d_off d))
               a2 a3 (Z_to_bv 64 idx) a5 a6 a7 s2 (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 mm)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x284))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros HI FIN DS HD HM HLM HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR k.
  unfold k.
  assert (I : idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3 \/ idx = 4 \/ idx = 5 \/ idx = 6 \/ idx = 7 \/ idx = 8 \/ idx = 9 \/ idx = 10) by lia.
  destruct I as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
Qed.

 
Lemma read_tabk_11_21A : forall ra sp gp tp t0 t1 t2 s1 s2 a2 a3 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd L mm lo idx : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc),
  11 <= idx <= 21 ->
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> 0 <= d_off d -> 2 <= mm <= L -> L <= MAX_RW_COUNT -> d_off d + mm < 2 ^ 63 ->
  rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk] ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z ->
  (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z ->
  wk_ctx 48 m sp tp lo -> wk_win m (bv_unsigned buf) L -> buf_rt_apartA (bv_unsigned buf) L ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  let k := short_fix mm (nthz short_tab idx) in
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m k (bv_unsigned errv) (file_copy_out s (d_off d) k)
                (set_slot s (fd - FD_BASE) (set_off d (d_off d + k))))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 (Z_to_bv 64 (mm + -1)) (Z_to_bv 64 (d_off d))
               a2 a3 (Z_to_bv 64 idx) a5 a6 a7 s2 (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 mm)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x284))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until d. intros HI FIN DS HD HM HLM HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SB1 SB2 SB3 CTX WB RTAP RSTK RERR k.
  unfold k.
  assert (I : idx = 11 \/ idx = 12 \/ idx = 13 \/ idx = 14 \/ idx = 15 \/ idx = 16 \/ idx = 17 \/ idx = 18 \/ idx = 19 \/ idx = 20 \/ idx = 21) by lia.
  destruct I as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
  - lstep. lstep. lstep. lstep. lstep.
    eapply read_at_298A.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HM | exact HLM | exact HDK | exact BUF | exact SC | exact ERR
               | exact ST | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SB1 | exact SB2
               | exact SB3 | (unfold nthz; cbn; lia)].
Qed.

 
Local Ltac fold_cls6 en EN' :=
  repeat match goal with
  | |- context [Z.land (Z.land (en + ?X) 18446744073709551615) 255] =>
      first [change (Z.land (Z.land (en + X) 18446744073709551615) 255) with (cls6_core en);
             rewrite (cls6_ok en EN')
            | change (Z.land (Z.land (en + X) 18446744073709551615) 255) with (cls6_core2 en);
              rewrite (cls6_ok2 en EN')]
  | H : context [Z.land (Z.land (en + ?X) 18446744073709551615) 255] |- _ =>
      first [change (Z.land (Z.land (en + X) 18446744073709551615) 255) with (cls6_core en) in H;
             rewrite (cls6_ok en EN') in H
            | change (Z.land (Z.land (en + X) 18446744073709551615) 255) with (cls6_core2 en) in H;
              rewrite (cls6_ok2 en EN') in H]
  end.

Local Ltac fold_idx en EN' :=
  repeat match goal with
  | |- context [Z.land (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + ?Y) 18446744073709551615] =>
      change (Z.land (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + Y) 18446744073709551615)
        with (idx_core2 en);
      rewrite (idx_ok2 en EN')
  | H : context [Z.land (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + ?Y) 18446744073709551615] |- _ =>
      change (Z.land (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + Y) 18446744073709551615)
        with (idx_core2 en) in H;
      rewrite (idx_ok2 en EN') in H
  end.

 
Local Ltac rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUF SEPB CTX :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 48 + 48) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evtF_done; unfold tramp_sys_read_postA;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |];
  split;
  [ apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
    let Ha := fresh "Ha" in
    intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP1, SEP2, SEP3; lia
  | split; [exact ERR |]; split; [
    let HB := fresh "HB" in let S1 := fresh "S1" in let S2 := fresh "S2" in let S3 := fresh "S3" in
    intro HB; cbn [length map skipn]; rewrite Nat.sub_0_r; apply buf_nil_splitA;
    destruct (SEPB HB) as (S1 & S2 & S3);
    refine (rw_cells_magree psegsAUS _ m _ _ _ (magree_of_munch psegsAUS _ m _ MU2 WM) (proj1 BUF HB) _);
    let a := fresh "a" in let Ha := fresh "Ha" in
    intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct S2, S3; lia
    | wk_shz_close m MU2 CTX ] ].

 
Local Ltac rok_close FR ST sp m MU WM MI ERR SCK BUF MU2 CTX :=
  release_frame FR ST (bv_unsigned sp);
  try (replace (bv_unsigned sp - 48 + 48) with (bv_unsigned sp) by lia; rewrite (Z_to_bv_unsigned_id sp));
  apply evtF_done; unfold tramp_sys_read_postA;
  do 15 eexists; split; [reflexivity |];
  split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |];
  split; [exact (proj1 SCK) |]; split; [rewrite Z_to_bv_unsigned_id; exact (proj1 ERR) |];
  split; [ let HB := fresh "HB" in
    intro HB; cbn [length map skipn]; rewrite Nat.sub_0_r; apply buf_nil_splitA; exact (proj1 BUF HB)
  | wk_shz_close m MU2 CTX ].

 
Lemma read_at_138A : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd en L mm m2 lo dst : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc) (r e' : Z) (bs : list Z) (s' : sysS),
  read_go s (bv_unsigned errv) fd (bv_unsigned buf =? 0) en d mm = (r, e', bs, s') ->
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> d_status d = dst -> - 2 ^ 31 <= dst < 2 ^ 31 -> - 2 ^ 63 <= d_off d ->
  (en = -1 \/ 0 <= en < 256) ->
  0 <= m2 < 2 ^ 63 -> mm = (if m2 <? MAX_RW_COUNT then m2 else MAX_RW_COUNT) -> mm <= L -> L <= MAX_RW_COUNT ->
  (1 <= mm -> 0 <= d_off d) -> d_off d + mm < 2 ^ 63 ->
  (bv_unsigned buf <> 0 \/ m2 = 0) ->
  (bv_unsigned buf <> 0 -> rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk]) ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0 ->
     (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  wk_ctx 48 m sp tp lo ->
  (bv_unsigned buf <> 0 -> buf_asanA m RNG (bv_unsigned buf) L) ->
  (bv_unsigned buf <> 0 -> buf_rt_apartA (bv_unsigned buf) L) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m r e' bs s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) (Z_to_bv 64 m2)
               (Z_to_bv 64 en) a4 a5 a6 a7 s2 (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 mm)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x138))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until s'. intros MODEL FIN DS DST DR HD0 EN HM2 HWE HML HLM HPOS HDK HB BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SEPB CTX BAS RTAC RSTK RERR.
  unfold read_go in MODEL.
  replace ((bv_unsigned buf =? 0) && negb (mm =? 0)) with false in MODEL
    by (destruct HB as [HB | HB];
        [ replace (bv_unsigned buf =? 0) with false by (symmetry; apply Z.eqb_neq; exact HB); reflexivity
        | replace (mm =? 0) with true
            by (symmetry; apply Z.eqb_eq; rewrite HWE; destruct (Z.ltb_spec m2 MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia);
          destruct (bv_unsigned buf =? 0); reflexivity ]).
  cbv iota in MODEL.
  unfold entry_class, entry_arg in MODEL. change (nclass K_READ) with 6 in MODEL.
  pose proof (conj SC I) as SCK. pose proof (conj ERR I) as ERRK.
  pose proof (conj BUF I) as BUFK.
  pose proof (munch_refl [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          (bv_unsigned buf, bv_unsigned buf + L); (errno_addr tp, errno_addr tp + 4);
                          stk_shadow_ivlA sp READ_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, READ_DEPTH_A, READ_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  unfold SYS_END, PLAN_TAB in SEP2, SEP3.
  lstep. if_cases K1; zify_cond K1.
  {  
    apply (proj1 (land_en_neg' en EN)) in K1.
    replace (en <? 0) with true in MODEL by (symmetry; apply Z.ltb_lt; exact K1). cbv iota in MODEL.
    change (0 =? 1) with false in MODEL. change (0 =? 2) with false in MODEL. change (0 =? 3) with false in MODEL.
    change (0 =? 4) with false in MODEL. change (0 =? 5) with false in MODEL. cbn [andb] in MODEL. cbv iota in MODEL.
    injection MODEL as <- <- <- <-.
    eapply read_finA.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD0 | exact HM2 | exact HWE | exact HML | exact HLM | exact HPOS | exact HDK
               | exact HB | exact BUF | exact SC | exact ERR | exact ST | exact LO | exact FR | exact MI | exact SEP1
               | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact SEPB]. }
  assert (EN' : 0 <= en < 256)
    by (destruct EN as [E1 | E1]; [subst en; exfalso; vm_compute in K1; discriminate K1 | exact E1]).
  replace (en <? 0) with false in MODEL by (symmetry; apply Z.ltb_ge; lia). cbv iota in MODEL.
  pose proof (Z.mod_pos_bound en 6 ltac:(lia)) as M6.
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_cases KD; zify_cond KD.
  {  
    fold_cls6 en EN'.
    assert (C0 : en mod 6 = 0).
    { destruct (Z.eq_dec (en mod 6) 0) as [E0 | E0]; [exact E0 |].
      rewrite (land_ones_id (en mod 6 + -1) ltac:(lia)) in KD. lia. }
    rewrite C0 in MODEL.
    change (0 =? 1) with false in MODEL. change (0 =? 2) with false in MODEL. change (0 =? 3) with false in MODEL.
    change (0 =? 4) with false in MODEL. change (0 =? 5) with false in MODEL. cbn [andb] in MODEL. cbv iota in MODEL.
    injection MODEL as <- <- <- <-.
    eapply read_finA.
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD0 | exact HM2 | exact HWE | exact HML | exact HLM | exact HPOS | exact HDK
               | exact HB | exact BUF | exact SC | exact ERR | exact ST | exact LO | exact FR | exact MI | exact SEP1
               | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact SEPB]. }
  fold_cls6 en EN'.
  assert (C : en mod 6 = 1 \/ en mod 6 = 2 \/ en mod 6 = 3 \/ en mod 6 = 4 \/ en mod 6 = 5).
  { destruct (Z.eq_dec (en mod 6) 0) as [E0 | E0].
    - exfalso. rewrite E0 in KD. vm_compute in KD. apply KD. reflexivity.
    - rewrite (land_ones_id (en mod 6 + -1) ltac:(lia)) in KD. lia. }
  destruct C as [C | [C | [C | [C | C]]]]; rewrite C; rewrite C in MODEL.
  all: lstep; lstep; lstep; lstep; lstep; lstep; lstep; lstep.
  -  
    change (1 =? 1) with true in MODEL. cbv iota in MODEL.
    lstep. lstep. if_cases KS1; zify_cond KS1.
    +  
      try rewrite (land_ones_id m2 ltac:(lia)) in KS1.
      assert (W1 : mm < 2) by (clear - HWE KS1 HM2; rewrite HWE; destruct (Z.ltb_spec m2 MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia).
      replace (mm >=? 2) with false in MODEL by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia). cbv iota in MODEL.
      injection MODEL as <- <- <- <-.
      eapply read_finA.
      all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD0 | exact HM2 | exact HWE | exact HML | exact HLM | exact HPOS | exact HDK
                 | exact HB | exact BUF | exact SC | exact ERR | exact ST | exact LO | exact FR | exact MI | exact SEP1
                 | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact SEPB].
    + try rewrite (land_ones_id m2 ltac:(lia)) in KS1.
      assert (W2 : 2 <= mm) by (clear - HWE KS1 HM2; rewrite HWE; destruct (Z.ltb_spec m2 MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia).
      replace (mm >=? 2) with true in MODEL by (symmetry; rewrite Z.geb_leb; apply Z.leb_le; lia). cbv iota in MODEL.
      rewrite short_count_fix in MODEL. change SHORT_N with 24 in MODEL.
      pose proof (Z.mod_pos_bound (en / 6) 24 ltac:(lia)) as M24.
      assert (BN : bv_unsigned buf <> 0) by (destruct HB as [HB | HB]; [exact HB | exfalso; lia]).
      pose proof (BUF BN) as BUF'. destruct (SEPB BN) as (SB1 & SB2 & SB3).
    assert (WB : wk_win m (bv_unsigned buf) L) by (destruct (BAS BN) as [Z0 | W]; [exfalso; lia | exact W]).
    pose proof (RTAC BN) as RTAP.
      assert (HD : 0 <= d_off d) by (apply HPOS; lia).
      whide SEP1. whide SEP2. whide SEP3. whide SEPB. whide SB1. whide SB2. whide SB3. whide HB. whide EN. whide BUF.
      whide HPOS. whide DR.
      lstep. lstep. lstep. lstep. lstep. lstep. lstep. if_cases KI; zify_cond KI.
      *  
        fold_idx en EN'.
        rewrite KI in MODEL. change (23 =? 22) with false in MODEL. change (23 =? 23) with true in MODEL.
        cbv iota in MODEL. injection MODEL as <- <- <- <-.
        lstep. lstep.
        eapply read_at_298A.
        all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HLM | exact HDK | exact BUF' | exact SC | exact ERR | exact ST
                   | exact LO | exact FR | exact MI | exact SEP1 | (unfold SYS_END, PLAN_TAB; exact SEP2)
                   | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact SB1 | exact SB2 | exact SB3 | lia].
      * fold_idx en EN'.
        lstep. lstep. lstep. if_cases KJ; zify_cond KJ.
        --  
           try fold_idx en EN'.
           try rewrite (land255_id ((en / 6) mod 24) ltac:(clear - M24; lia)) in KJ.
           replace ((en / 6) mod 24 =? 22) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KJ).
           replace ((en / 6) mod 24 =? 23) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KI).
           cbv iota in MODEL. injection MODEL as <- <- <- <-.
           match goal with |- context [Z_to_bv 64 (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + ?Y)] =>
             rewrite <- (Z_to_bv_land_ones (Z.shiftr (Z.land (Z.land en 255 * 171) 18446744073709551615) 10 + Y))
           end.
           fold_idx en EN'.
           destruct (Z_le_gt_dec ((en / 6) mod 24) 10) as [L10 | L10].
           ++ eapply read_tabk_0_10A.
              all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HLM | exact HDK | exact BUF' | exact SC | exact ERR
                         | exact ST | exact LO | exact FR | exact MI | exact SEP1 | (unfold SYS_END, PLAN_TAB; exact SEP2)
                         | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact SB1 | exact SB2 | exact SB3 | lia].
           ++ eapply read_tabk_11_21A.
              all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HLM | exact HDK | exact BUF' | exact SC | exact ERR
                         | exact ST | exact LO | exact FR | exact MI | exact SEP1 | (unfold SYS_END, PLAN_TAB; exact SEP2)
                         | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact SB1 | exact SB2 | exact SB3 | lia].
        --  
           try fold_idx en EN'.
           try rewrite (land255_id ((en / 6) mod 24) ltac:(clear - M24; lia)) in KJ.
           rewrite KJ in MODEL. change (22 =? 22) with true in MODEL. cbv iota in MODEL.
           injection MODEL as <- <- <- <-.
           lstep. lstep.
           rewrite (Z.shiftr_div_pow2 mm 1) by lia. change (2 ^ 1) with 2.
           pose proof (Z.div_pos mm 2 ltac:(lia) ltac:(lia)) as D1.
           pose proof (Z.div_le_upper_bound mm 2 mm ltac:(lia) ltac:(lia)) as D2.
           eapply read_at_298A.
           all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD | exact HLM | exact HDK | exact BUF' | exact SC | exact ERR | exact ST
                      | exact LO | exact FR | exact MI | exact SEP1 | (unfold SYS_END, PLAN_TAB; exact SEP2)
                      | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact SB1 | exact SB2 | exact SB3 | lia].
  -  
    change (2 =? 1) with false in MODEL. change (2 =? 2) with true in MODEL. cbv iota in MODEL.
    injection MODEL as <- <- <- <-.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    rok_close FR ST sp m MU WM MI ERRK SCK BUFK MU2 CTX.
  -  
    change (3 =? 1) with false in MODEL. change (3 =? 2) with false in MODEL. change (3 =? 3) with true in MODEL.
    cbv iota in MODEL. injection MODEL as <- <- <- <-.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEPB CTX.
  -  
    change (4 =? 1) with false in MODEL. change (4 =? 2) with false in MODEL. change (4 =? 3) with false in MODEL.
    change (4 =? 4) with true in MODEL. cbv iota in MODEL. injection MODEL as <- <- <- <-.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
    rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEPB CTX.
  -  
    change (5 =? 1) with false in MODEL. change (5 =? 2) with false in MODEL. change (5 =? 3) with false in MODEL.
    change (5 =? 4) with false in MODEL. change (5 =? 5) with true in MODEL. cbv iota in MODEL.
    unfold nonblock in MODEL. rewrite DST in MODEL. cbn [andb] in MODEL. rewrite <- nonblock_byte in MODEL.
    pose proof SC as SC1. destruct SC1 as (_ & _ & _ & _ & _ & WF).
    assert (Hi : 0 <= fd - 3 < NFD) by (unfold NFD; lia).
    pose proof SC as SC2. apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s (fd - 3) WF Hi)) in SC2.
    destruct SC2 as (_ & _ & _ & _ & _ & _ & CD & _ & _ & _ & _ & _).
    rewrite DS in CD. unfold desc_cells in CD. rewrite DST in CD.
    replace (AddrAUS.d_fabsent + 88 + 24 * (fd - 3)) with (AddrAUS.d_fabsent + 24 * (fd - 3) + 88) in CD by lia.
    apply cd_status_split in CD.
    pose proof RIMG as RIMGc.
    lstep. clear RIMGc. lstep. lstep. if_cases KNB; zify_cond KNB.
    +  
      rewrite unsigned_byte_mod in KNB.
      replace (Z.land ((dst / 256) mod 256) 8 =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact KNB).
      injection MODEL as <- <- <- <-.
      clear CD KNB.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEPB CTX.
    +  
      rewrite unsigned_byte_mod in KNB.
      replace (Z.land ((dst / 256) mod 256) 8 =? 0) with true in MODEL by (symmetry; apply Z.eqb_eq; exact KNB).
      injection MODEL as <- <- <- <-.
      clear CD KNB.
      eapply read_finA.
      all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact HD0 | exact HM2 | exact HWE | exact HML | exact HLM | exact HPOS | exact HDK
                 | exact HB | exact BUF | exact SC | exact ERR | exact ST | exact LO | exact FR | exact MI | exact SEP1
                 | (unfold SYS_END, PLAN_TAB; exact SEP2) | (unfold SYS_END, PLAN_TAB; exact SEP3) | exact SEPB].
Qed.

 
Lemma read_at_118A : forall ra sp gp tp t0 t1 t2 s1 s2 a0 a4 a5 a6 a7 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS) (errv buf : word) (fd en L mm m2 lo dst : Z)
    (junk : list byte) (s0o s1o s2o s3o s4o : word) (d : desc) (r e' : Z) (bs : list Z) (s' : sysS),
  read_go s (bv_unsigned errv) fd (bv_unsigned buf =? 0) en d mm = (r, e', bs, s') ->
  3 <= fd < 67 -> fd_slot s (fd - 3) = d -> d_status d = dst -> - 2 ^ 31 <= dst < 2 ^ 31 -> - 2 ^ 63 <= d_off d ->
  (en = -1 \/ 0 <= en < 256) ->
  0 <= m2 < 2 ^ 63 -> mm = (if m2 <? MAX_RW_COUNT then m2 else MAX_RW_COUNT) -> mm <= L -> L <= MAX_RW_COUNT ->
  (1 <= mm -> 0 <= d_off d) -> d_off d + mm < 2 ^ 63 ->
  (bv_unsigned buf <> 0 -> rw_cells psegsAUS m (bv_unsigned buf) [CB (Z.to_nat L) junk]) ->
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
  stk psegsAUS m lo (bv_unsigned sp - 48) -> (lo <= bv_unsigned sp - 48)%Z ->
  rw_cells psegsAUS m (bv_unsigned sp - 48) [C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra] ->
  mem_inv psegsAUS m ->
  (errno_addr tp + 4 <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= errno_addr tp)%Z ->
  (SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (SYS_END AddrAUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrAUS.d_fabsent)%Z ->
  (bv_unsigned buf <> 0 ->
     (bv_unsigned buf + L <= PLAN_TAB AddrAUS.d_fabsent \/ SYS_END AddrAUS.d_fabsent <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= bv_unsigned sp - (48 + 4096) \/ bv_unsigned sp <= bv_unsigned buf)%Z /\
     (bv_unsigned buf + L <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned buf)%Z) ->
  wk_ctx 48 m sp tp lo ->
  (bv_unsigned buf <> 0 -> buf_asanA m RNG (bv_unsigned buf) L) ->
  (bv_unsigned buf <> 0 -> buf_rt_apartA (bv_unsigned buf) L) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 ->
  evtF psegsAUS RNG (tramp_sys_read_postA ra sp gp tp s0o s1o s2o s3o s4o s5 s6 s7 s8 s9 s10 s11 F fc lo
                (bv_unsigned buf) L junk m r e' bs s')
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 buf s1 a0 (Z_to_bv 64 (d_off d)) (Z_to_bv 64 m2)
               (Z_to_bv 64 en) a4 a5 a6 a7 s2 (Z_to_bv 64 (AddrAUS.d_fabsent + 24 * (fd - 3))) (Z_to_bv 64 mm)
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sys_read + 0x118))) fc None m (seg_rom psegsAUS)).
Proof.
  intros until s'. intros MODEL FIN DS DST DR HD0 EN HM2 HWE HML HLM HPOS HDK BUF SC ERR ST LO FR MI SEP1 SEP2 SEP3 SEPB CTX BAS RTAC RSTK RERR.
  lstep. if_cases K8; zify_cond K8.
  -  
    eapply read_at_138A; [exact MODEL | ..].
    all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact DST | exact DR | exact HD0 | exact EN | exact HM2 | exact HWE | exact HML
               | exact HLM | exact HPOS | exact HDK | (left; exact K8) | exact BUF | exact SC | exact ERR | exact ST | exact LO
               | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SEPB].
  - lstep. if_cases K9; zify_cond K9.
    +  
      try rewrite (land_ones_id m2 ltac:(lia)) in K9.
      eapply read_at_138A; [exact MODEL | ..].
      all: first [exact FIN | exact CTX | exact RSTK | exact RERR | exact BAS | exact RTAC | exact WB | exact RTAP | exact DS | exact DST | exact DR | exact HD0 | exact EN | exact HM2 | exact HWE | exact HML
                 | exact HLM | exact HPOS | exact HDK | (right; exact K9) | exact BUF | exact SC | exact ERR | exact ST
                 | exact LO | exact FR | exact MI | exact SEP1 | exact SEP2 | exact SEP3 | exact SEPB].
    +  
      try rewrite (land_ones_id m2 ltac:(lia)) in K9.
      unfold read_go in MODEL.
      replace (bv_unsigned buf =? 0) with true in MODEL by (symmetry; apply Z.eqb_eq; exact K8).
      replace (mm =? 0) with false in MODEL
        by (symmetry; apply Z.eqb_neq; rewrite HWE; destruct (Z.ltb_spec m2 MAX_RW_COUNT); unfold MAX_RW_COUNT in *; lia).
      cbn [andb negb] in MODEL. injection MODEL as <- <- <- <-.
      pose proof (conj SC I) as SCK. pose proof (conj BUF I) as BUFK.
      pose proof (munch_refl [(bv_unsigned sp - READ_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                              (bv_unsigned buf, bv_unsigned buf + L); (errno_addr tp, errno_addr tp + 4);
                              stk_shadow_ivlA sp READ_DEPTH_A]%Z m) as MU.
      unfold stk_shadow_ivlA, READ_DEPTH_A, READ_DEPTH, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
      pose proof (wmono_refl psegsAUS m) as WM.
      pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
      unfold SYS_END, PLAN_TAB in SEP2, SEP3.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep. try lstep.
      rerr_close FR ST sp m MU MU2 WM MI ERR SCK SEP1 SEP2 SEP3 BUFK SEPB CTX.
Qed.

End RtA.
