(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzErrorS StrError GzWrite_m SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt GzCallP GzWriteS GzVacateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzOpenS StdioFiles GzDpostSeqP GzRpresFreshP GzVprintfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_pop_arg F_printf_iface F_vsnprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition gzv_body {G} (hk : ZHooksS.gzhooks G) (g0 : gzst) (out : list Z) (r : Z) : ZIface.SM G (Z * gzst) :=
  let g := if gz_avail_in g0 =? 0 then gz_set_next_in (GpBuf 0) g0 else g0 in
  let off := gzv_off (gz_next_in g) + gz_avail_in g in
  let n := gz_size g in
  let bs1 := gzv_splice (gzv_inb g) (off + n - 1) [0] in
  let k := Z.min r (n - 1) in
  let bs2 := gzv_splice bs1 off (firstn (Z.to_nat k) out ++ [0]) in
  let g := gzv_set_inb bs2 g in
  if (r =? 0) || (r <? 0) || (n <=? r) || negb (nth (Z.to_nat (off + n - 1)) bs2 0 =? 0)
  then ZIface.sret (0, g)
  else gzv_tail hk g r.

Section GzVprintfPhases.
  Context {rc : runConstT}.

   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable GZERROR_STACK_S : Z.
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  #[local] Notation STK := (GzVprintfS.GZVPRINTF_STACK_S GZERROR_STACK_S).
  #[local] Notation TICKS := GzVprintfS.GZVPRINTF_TICKS_S.
  #[local] Notation cpre := (@gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Notation cpost := (gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Notation POST := (GzVprintfS.gzv_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                              gz_defrep gz_infrep gz_rhinv).
  #[local] Notation ZL m := (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m).

   
  Definition gzv_pre (ra sp tp a0 a1 a2 : word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list Printf_model.parg)
      (ps : list (list Z)) (r : Z) (canary : word) : Prop :=
    bv_unsigned a0 = p /\ 0 < p /\ a1 = Z_to_bv 64 A /\ a2 = Z_to_bv 64 VA
    /\ gz_ahandle psegsS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g
    /\ cpre STK TICKS m st d LB LBL ra sp tp fc lo B
    /\ bytes_at psegsS m A (F_fmt_fp_lib.zb fmt) /\ Forall (fun c => 0 <= c < 256) fmt
    /\ Printf_model2.pass1_ok2 fmt = true
    /\ 65536 <= A /\ A + Prelim.zlength fmt <= F_printf_iface.STATIC_SPLIT
    /\ (forall i, 0 <= i < Prelim.zlength fmt -> seg_rom psegsS (Mem.wa (A + i)) <> None)
    /\ (forall x, A <= x < A + Prelim.zlength fmt -> ~ gzfp (Lof d LBL) p g x)
    /\ F_pop_arg.va_area m VA slots /\ bv_unsigned sp <= VA /\ VA + 8 * Prelim.zlength slots <= 2^64
    /\ (forall x, VA <= x < VA + 8 * Prelim.zlength slots -> ~ gz_xsys SYS_B sched_fp tp x)
    /\ GzVprintfS.args_vp psegsS SYS_B sched_fp rclientS m (Lof d LBL) p g (LB ++ LBL) sp tp slots args
    /\ Printf_model2.printf_pieces2 fmt args = Some (ps, r)
    /\ gz_pos g + gz_skip g + gz_have g + r <= GZ_OFF_MAX
    /\ Printf_ref2s.star_args_ok fmt args
    /\ Forall (fun a => match a with Printf_model.PA_g _ => False | _ => True end) args
    /\ StdioFiles.ssp_cells m canary
    /\ str_out GzVprintfS.STALL_A (Prelim.zlength STALL_MSG + 1).

  

  Definition gzv_mid (ra sp tp s0 s1 s2 s3 s4 : word) (m : mem) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
      (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list Printf_model.parg) (r : Z) (canary : word) (T1 : Z)
      (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32) : Prop :=
    let X1 := fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g1 a in
     
    rw_cells psegsS m1 (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk psegsS m1 lo (bv_unsigned sp - 48)
     
    /\ gz_whandle psegsS bmapS gz_defrep gz_infrep m1 d1 LBL1 p g1 /\ gz_size g1 <> 0
     
    /\ cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B
    /\ gz_bkeep d d1 LBL X1 /\ gz_lkeep bmapS d d1 LBL LBL1
     
    /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
    /\ cpre STK T1 m1 st1 d1 LB LBL1 ra sp tp fc1 lo B
     
    /\ bytes_at psegsS m1 A (F_fmt_fp_lib.zb fmt)
    /\ F_pop_arg.va_area m1 VA slots
    /\ GzVprintfS.args_vp psegsS SYS_B sched_fp rclientS m1 (Lof d1 LBL1) p g1 (LB ++ LBL) sp tp slots args
     
    /\ (exists canary' : word, StdioFiles.ssp_cells m1 canary')
     
    /\ gz_pos g1 + gz_skip g1 + gz_have g1 + r <= GZ_OFF_MAX
    

    /\ (forall a, gzfp (Lof d1 LBL1) p g1 a -> gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a)
     
    /\ DState.d_alloc_n d <= DState.d_alloc_n d1.

  

  Definition gzv_ms (off : Z) (rax sp gp tp u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 w4 s5 s6 s7 s8 s9 s10 s11
      u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem) : machine_state :=
    MS (mkR rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 w4 s5 s6 s7 s8 s9 s10
            s11 u3 u4 u5 u6)
       F1 (Z_to_bv 64 (AddrPS.f_gzvprintf + off)) fc1 None m1 (seg_rom psegsS).

  

  Definition gzv_head_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z)
           (canary : word),
      gzv_pre ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
      (forall (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem)
              (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst),
         gzv_mid ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B A VA fmt slots args r canary
           (GzVacateS.GZVACATE_TICKS_S + GzOpenS.GZERROR_TICKS) m1 st1 d1 LBL1 g1 fc1 ->
         (gz_err g1 = 0 \/ gz_again g1 <> 0) ->
         (forall b s k, gz_in g1 = Some (b, s) -> Lof d1 LBL1 b = Some k -> gz_avail_in g1 <> 0 ->
            bv_unsigned w3 = gz_ptr_val (blk_addr k) (gz_next_in g1)) ->
         implM psegsS (ZL (fun hk => gzv_body hk g1 (concat ps) r) d1) st1
           (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
           (gzv_ms 0x104 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                   F1 fc1 m1)) ->
      implM psegsS (ZL (fun hk => gzvprintf_x hk g (concat ps) r) d) st
        (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzvprintf) fc None m (seg_rom psegsS)).

   
  Definition gzv_printf_stmt : Prop :=
    forall (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z)
           (canary : word)
           (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 w4 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32) (m1 : mem)
           (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst),
      gzv_pre ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
      gzv_mid ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B A VA fmt slots args r canary
        (GzVacateS.GZVACATE_TICKS_S + GzOpenS.GZERROR_TICKS) m1 st1 d1 LBL1 g1 fc1 ->
      (gz_err g1 = 0 \/ gz_again g1 <> 0) ->
      (forall b s k, gz_in g1 = Some (b, s) -> Lof d1 LBL1 b = Some k -> gz_avail_in g1 <> 0 ->
         bv_unsigned w3 = gz_ptr_val (blk_addr k) (gz_next_in g1)) ->
      (forall (rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x1 x2 x3 x4 v3 v4 v5 v6 : word) (F2 : bvmap 5 word) (fc2 : bv 32)
              (m2 : mem) (st2 : PState) (d2 : DS) (LBL2 : list block) (g2 : gzst),
         gzv_mid ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B A VA fmt slots args r canary
           (GzVacateS.GZVACATE_TICKS_S + GzOpenS.GZERROR_TICKS) m2 st2 d2 LBL2 g2 fc2 ->
         bv_unsigned e0 = r -> 0 < r -> r < gz_size g2 ->
         (exists q, gz_next_in g2 = GpBuf q /\ 0 <= q /\ q + gz_avail_in g2 <= gz_size g2
                    /\ q + gz_avail_in g2 + r <= 2 * gz_want g2
                     
                    /\ (forall b s k, gz_in g2 = Some (b, s) -> Lof d2 LBL2 b = Some k ->
                          exists j1 j2, rw_cells psegsS m2 (blk_addr k)
                            [CB (Z.to_nat q) j1; CB (Z.to_nat (gz_avail_in g2 + r)) (zbytes (gz_slice s q (q + gz_avail_in g2 + r)));
                             CB (length s - Z.to_nat (q + gz_avail_in g2 + r)) j2])) ->
         implM psegsS (ZL (fun hk => gzv_tail hk g2 r) d2) st2
           (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
           (gzv_ms 0x1bc rax' sp gp tp v0 v1 v2 a0 x1 e0 e1 e2 e3 e4 e5 e6 e7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
                   F2 fc2 m2)) ->
      implM psegsS (ZL (fun hk => gzv_body hk g1 (concat ps) r) d1) st1
        (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (gzv_ms 0x104 rax sp gp tp u0 u1 u2 a0 a2 c0 c1 c2 c3 c4 c5 c6 c7 a1 w3 w4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
                F1 fc1 m1).

   
  Definition gzv_tail_stmt : Prop :=
    forall (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z)
           (canary : word)
           (rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x1 x2 x3 x4 v3 v4 v5 v6 : word) (F2 : bvmap 5 word) (fc2 : bv 32)
           (m2 : mem) (st2 : PState) (d2 : DS) (LBL2 : list block) (g2 : gzst),
      gzv_pre ra sp tp a0 a1 a2 fc m st d LB LBL p g lo B A VA fmt slots args ps r canary ->
      gzv_mid ra sp tp s0 s1 s2 s3 s4 m d LB LBL p g lo B A VA fmt slots args r canary
        (GzVacateS.GZVACATE_TICKS_S + GzOpenS.GZERROR_TICKS) m2 st2 d2 LBL2 g2 fc2 ->
      bv_unsigned e0 = r -> 0 < r -> r < gz_size g2 ->
      (exists q, gz_next_in g2 = GpBuf q /\ 0 <= q /\ q + gz_avail_in g2 <= gz_size g2
                 /\ q + gz_avail_in g2 + r <= 2 * gz_want g2
                  
                 /\ (forall b s k, gz_in g2 = Some (b, s) -> Lof d2 LBL2 b = Some k ->
                       exists j1 j2, rw_cells psegsS m2 (blk_addr k)
                         [CB (Z.to_nat q) j1; CB (Z.to_nat (gz_avail_in g2 + r)) (zbytes (gz_slice s q (q + gz_avail_in g2 + r)));
                          CB (length s - Z.to_nat (q + gz_avail_in g2 + r)) j2])) ->
      implM psegsS (ZL (fun hk => gzv_tail hk g2 r) d2) st2
        (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (gzv_ms 0x1bc rax' sp gp tp v0 v1 v2 a0 x1 e0 e1 e2 e3 e4 e5 e6 e7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
                F2 fc2 m2).
End GzVprintfPhases.
