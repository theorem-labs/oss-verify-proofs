(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
                                                                                                                   
                                                   
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.                                                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.                                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.                                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZcStmtDU.                                                                   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZcStmtDUE.
  Context {rc : runConstT}.

  Definition zc_post_e (d : DS) (st : PState) (LB : list block) (m : mem) (errv : word) (den : bool) (lo ab dst dcap dlc slc : Z)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried
      /\ frm0 fc'
      /\ RHEAP st' LB m' /\ ps_so st' = ps_so st
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS
      /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 (if den then Z_to_bv 64 12 else errv)] /\ rauxv_ok m' ab
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegsUS m' dst [CB (length out) (to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegsUS m' dlc [C8 (Z_to_bv 64 dlen')]
      /\ (slc <> 0 -> rw_cells psegsUS m' slc [C8 (Z_to_bv 64 slen')])
      /\ rpres LB (bv_unsigned sp) (zcX dst dcap dlc slc) m m'
                                                                                                                     
      /\ -2^31 <= rcv < 2^31 /\ dlen' = zlength out /\ 0 <= slen' < 2^64.

  Definition zc_postu_e (d : DS) (st : PState) (LB : list block) (m : mem) (errv : word) (den : bool) (lo ab dst dcap dlc slc : Z)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (rcv : Z) (out : list Z) (dlen' slen' : Z) (d' : DS) (st' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (junk' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
      /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried
      /\ frm0 fc'
      /\ RHEAP st' LB m' /\ ps_so st' = ps_so st
      /\ d' = sd_alloc_n d (d_alloc_n d') /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZC_TICKS
      /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 (if den then Z_to_bv 64 12 else errv)] /\ rauxv_ok m' ab
      /\ zlength out <= dcap /\ Forall (fun b => 0 <= b < 256) out
      /\ rw_cells psegsUS m' dst [CB (length out) (to_bytes out); CB (Z.to_nat (dcap - zlength out)) junk']
      /\ rw_cells psegsUS m' dlc [C8 (Z_to_bv 64 dlen')]
      /\ (slc <> 0 -> rw_cells psegsUS m' slc [C8 (Z_to_bv 64 slen')])
      /\ rpres LB (bv_unsigned sp) (zcX dst dcap dlc slc) m m'
      /\ -2^31 <= rcv < 2^31 /\ (rcv = 0 -> dlen' = zlength out) /\ 0 <= dlen' <= dcap /\ 0 <= slen' < 2^64.

  Definition compress2_stmtU_e : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen level : Z) (inb : list Z) (junk : list byte) (errv : word),
                                                                             
      RHEAP st LB m -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> rw_cells psegsUS m RERRNO [C4 errv] -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
                                                    
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
                         
      bytes_at psegsUS m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < src ->
      rw_cells psegsUS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      -1 <= level <= 9 ->
                                                                                                  
      rclient_range LB (bv_unsigned sp) (src - 1) (zlength inb + 1) -> rclient_range LB (bv_unsigned sp) (dst - 1) (dlen + 1) ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) -> (dlc + 8 <= src \/ src + zlength inb <= dlc) ->
      ArmStmtSU.prelro_cells0 m -> (dst + dlen <= AddrUS.img_lo \/ AddrUS.img_hi <= dst) ->
      (dlc + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= dlc) -> (src + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= src) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegsUS (zliftD raw_malloc raw_free req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d) st
        (fun r st' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                          zc_post_e d st LB m errv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.compress2_m hk dlen inb level) d)) lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 level) a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 U_COMPRESS2) fc None m (seg_rom psegsUS)).

  Definition uncompress2_stmtU_e : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src slc dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> rw_cells psegsUS m RERRNO [C4 errv] -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegsUS m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 -> 0 < src ->
      rw_cells psegsUS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rw_cells psegsUS m slc [C8 (Z_to_bv 64 (zlength inb))] -> slc mod 8 = 0 -> 0 < slc ->
      rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) -> rclient_range LB (bv_unsigned sp) dst dlen ->
      rclient_range LB (bv_unsigned sp) dlc 8 -> rclient_range LB (bv_unsigned sp) slc 8 ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      (slc + 8 <= dst \/ dst + dlen <= slc) -> (slc + 8 <= src \/ src + zlength inb <= slc) -> (slc + 8 <= dlc \/ dlc + 8 <= slc) ->
      ArmStmtSU.prelro_cells0 m ->
      (dst + dlen <= AddrUS.img_lo \/ AddrUS.img_hi <= dst) -> bytes_at psegsUS m (src - 4) (to_bytes [0; 0; 0; 0]) ->
      (dlc + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= dlc) -> (slc + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= slc) ->
      (src + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= src - 4) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> slc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegsUS (zliftD raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          zc_postu_e d st LB m errv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d)) lo ab dst dlen dlc slc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 slc) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 U_UNCOMPRESS2) fc None m (seg_rom psegsUS)).

  Definition compress_stmtU_e : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> rw_cells psegsUS m RERRNO [C4 errv] -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegsUS m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 < src ->
      rw_cells psegsUS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rclient_range LB (bv_unsigned sp) (src - 1) (zlength inb + 1) -> rclient_range LB (bv_unsigned sp) (dst - 1) (dlen + 1) ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst - 1 \/ dst + dlen <= src - 1) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) -> (dlc + 8 <= src \/ src + zlength inb <= dlc) ->
      ArmStmtSU.prelro_cells0 m -> (dst + dlen <= AddrUS.img_lo \/ AddrUS.img_hi <= dst) ->
      (dlc + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= dlc) -> (src + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= src) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegsUS (zliftD raw_malloc raw_free req_zc G0 (fun hk => Deflate.compress_m hk dlen inb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(rcv, out, dlen') := res in
                          zc_post_e d st LB m errv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => Deflate.compress_m hk dlen inb) d)) lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 U_COMPRESS) fc None m (seg_rom psegsUS)).

  Definition uncompress_stmtU_e : Prop :=
    forall (d : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab dst dlc src dlen : Z) (inb : list Z) (junk : list byte) (errv : word),
      RHEAP st LB m -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> rw_cells psegsUS m RERRNO [C4 errv] -> Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZC_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      bytes_at psegsUS m src (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 -> 0 < src ->
      rw_cells psegsUS m dst [CB (Z.to_nat dlen) junk] -> 0 <= dlen < 2^31 -> 0 < dst ->
      rw_cells psegsUS m dlc [C8 (Z_to_bv 64 dlen)] -> dlc mod 8 = 0 ->
      rclient_range LB (bv_unsigned sp) (src - 4) (zlength inb + 4) -> rclient_range LB (bv_unsigned sp) dst dlen ->
      rclient_range LB (bv_unsigned sp) dlc 8 ->
      (src + zlength inb <= dst \/ dst + dlen <= src - 4) -> (dlc + 8 <= dst \/ dst + dlen <= dlc) ->
      (dlc + 8 <= src - 4 \/ src + zlength inb <= dlc) ->
      ArmStmtSU.prelro_cells0 m ->
      (dst + dlen <= AddrUS.img_lo \/ AddrUS.img_hi <= dst) -> bytes_at psegsUS m (src - 4) (to_bytes [0; 0; 0; 0]) ->
      (dlc + 8 <= AddrUS.img_lo \/ AddrUS.img_hi <= dlc) ->
      (src + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= src - 4) ->
      dst + dlen <= ab -> dlc + 8 <= ab -> src + zlength inb <= ab ->
      implM psegsUS (zliftD raw_malloc raw_free req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(res3, slen') := res in let '(rcv, out, dlen') := res3 in
                          zc_postu_e d st LB m errv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog req_zc G0 (fun hk => InflateHead.uncompress2_hm ivar_16 hk dlen inb (zlength inb)) d)) lo ab dst dlen dlc 0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rcv out dlen' slen' d' st' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 dlc) (Z_to_bv 64 src) (Z_to_bv 64 (zlength inb)) a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 U_UNCOMPRESS) fc None m (seg_rom psegsUS)).

                                                                       
  Record zc_libDUE : Prop := mkZcLibDUE {
    zc_compress2_e : compress2_stmtU_e;
    zc_uncompress2_e : uncompress2_stmtU_e;
    zc_compress_e : compress_stmtU_e;
    zc_uncompress_e : uncompress_stmtU_e
  }.
End ZcStmtDUE.
