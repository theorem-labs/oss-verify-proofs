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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP GzWriteS GzVacateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzOpenS StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_pop_arg F_printf_iface F_vsnprintf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model2 Printf_ref2s.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition STALL_A : Z := AddrPS.d_build_mode__extra + 197.

Section GzVprintf.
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
  Variable str_out : Z -> Z -> Prop.      
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable GZERROR_STACK_S : Z.           
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

   
  Definition GZVPRINTF_STACK_S : Z :=
    48 + Z.max (Z.max GZERROR_STACK_S GZVACATE_STACK_S) (Z.max (Z.max GZINIT_STACK_S GZZERO_STACK_S) F_vsnprintf.VSN_DEPTH).
  Definition GZVPRINTF_TICKS_S : Z :=
    GzOpenS.GZERROR_TICKS + GZINIT_TICKS_S + GZZERO_TICKS_S + GZCOMP_TICKS_S + GZVACATE_TICKS_S + GzOpenS.GZERROR_TICKS.

  

  Definition arg_vp (m : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block) (sp tp : word) (slot : word)
      (a : Printf_model.parg) : Prop :=
    match a with
    | Printf_model.PA_s s => exists slack : list byte,
        bytes_at psegsS m (bv_unsigned slot) (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256) s
        /\ ((- (bv_unsigned slot + Prelim.zlength s + 1)) mod 8 <= Prelim.zlength slack)
        /\ 0 < bv_unsigned slot
        /\ bv_unsigned slot + Prelim.zlength s + 1 + Prelim.zlength slack <= 2^47      
        /\ gz_str_kept SYS_B sched_fp rclientS LBs sp tp (bv_unsigned slot) (Prelim.zlength s + 1)
        /\ (bv_unsigned slot + Prelim.zlength s + 1 + Prelim.zlength slack <= RunConst.ATOP \/ bv_unsigned sp <= bv_unsigned slot)
        /\ (forall x, bv_unsigned slot <= x < bv_unsigned slot + Prelim.zlength s + 1 + Prelim.zlength slack ->
              ~ gzfp L p g x)      
    | Printf_model.PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned slot mod 2^32 = i mod 2^32
    | Printf_model.PA_u u => 0 <= u < 2^32 /\ bv_unsigned slot mod 2^32 = u
    | Printf_model.PA_g d => bv_unsigned slot = d
    | Printf_model.PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned slot = i mod 2^64
    | Printf_model.PA_lu u => 0 <= u < 2^64 /\ bv_unsigned slot = u
    end.
  Fixpoint args_vp (m : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block) (sp tp : word)
      (slots : list word) (args : list Printf_model.parg) : Prop :=
    match args with
    | [] => True
    | a :: args' => match slots with
                    | [] => False
                    | w :: slots' => arg_vp m L p g LBs sp tp w a /\ args_vp m L p g LBs sp tp slots' args'
                    end
    end.

  

  Definition gzv_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z)
      (m : mem) (g : gzst) (d : DS) : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g'), d') := res in
      exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (LBL' : list block),
      let X := fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d' LBL') p g' a in
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m st' d' m'
           LBL' fc' B
      /\ gz_bkeep d d' LBL X
      /\ gz_lkeep bmapS d d' LBL LBL'
      /\ gz_ahandle psegsS bmapS gz_defrep gz_infrep gz_rhinv m' d' LBL' p g'.

   
  Definition gzvprintf_stmtP : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z)
           (canary : word),
      bv_unsigned a0 = p -> 0 < p -> a1 = Z_to_bv 64 A -> a2 = Z_to_bv 64 VA ->
      gz_ahandle psegsS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g ->
      gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZVPRINTF_STACK_S GZVPRINTF_TICKS_S
        m st d LB LBL ra sp tp fc lo B ->
       
      bytes_at psegsS m A (F_fmt_fp_lib.zb fmt) -> Forall (fun c => 0 <= c < 256) fmt -> Printf_model2.pass1_ok2 fmt = true ->
      65536 <= A -> A + Prelim.zlength fmt <= F_printf_iface.STATIC_SPLIT ->
      (forall i, 0 <= i < Prelim.zlength fmt -> seg_rom psegsS (Mem.wa (A + i)) <> None) ->
       
      (forall x, A <= x < A + Prelim.zlength fmt -> ~ gzfp (Lof d LBL) p g x) ->
       
      F_pop_arg.va_area m VA slots -> bv_unsigned sp <= VA -> VA + 8 * Prelim.zlength slots <= 2^64 ->
      (forall x, VA <= x < VA + 8 * Prelim.zlength slots -> ~ gz_xsys SYS_B sched_fp tp x) ->
       
      args_vp m (Lof d LBL) p g (LB ++ LBL) sp tp slots args ->
       
      Printf_model2.printf_pieces2 fmt args = Some (ps, r) ->
       
      gz_pos g + gz_skip g + gz_have g + r <= GZ_OFF_MAX ->
       
      Printf_ref2s.star_args_ok fmt args ->
       
      Forall (fun a => match a with Printf_model.PA_g _ => False | _ => True end) args ->
      StdioFiles.ssp_cells m canary ->
       
      str_out STALL_A (Prelim.zlength STALL_MSG + 1) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => gzvprintf_x hk g (concat ps) r) d) st
        (gzv_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gzvprintf) fc None m (seg_rom psegsS)).
End GzVprintf.
