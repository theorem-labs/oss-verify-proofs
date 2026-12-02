(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require AddrAUo.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZtSyncA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ArmStmtA.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_INFLATE : Z := AddrAU.f_inflate.                          


Definition INFW_STACK_A : Z := 768 + 16384.
 
Definition INF_LENFIX_A : Z := AddrAU.d_lenfix.
Definition INF_DISTFIX_A : Z := AddrAU.d_distfix.
Definition INF_ORDER_A : Z := AddrAU.d_inflate__order.

 
Definition zi_cursorsA (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegs m (pv + AddrAUo.o_z_stream__next_in) [C8 (wz ni)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_in) [C4 (wz ai)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__next_out) [C8 (wz no)]
  /\ rw_cells psegs m (pv + AddrAUo.o_z_stream__avail_out) [C4 (wz ao)].

 
Definition in_blocksA (LBk : list ablk3) (P n : Z) : Prop :=
  exists b, In b LBk /\ ab3_addr b <= P /\ P + n <= ab3_addr b + ab3_size b.

 
 
Definition obuf_cells0A (m : mem) (HA : Z -> option Z) (key : Z) (o : option (list Z)) : Prop :=
  match o with
  | None => True
  | Some l => exists p, HA key = Some p /\ rw_cells psegs m p [ZtRepA.zbytesA l]
                      /\ 0 < p /\ p + Z.of_nat (length l) < 2^64 /\ Z.of_nat (length l) < 2^16
                      /\ Forall (fun v => 0 <= v < 256) l
  end.
Definition hrepA (m : mem) (HA : Z -> option Z) (id : Z) (g : gz_header) : Prop :=
  0 < id /\ (exists s, HA id = Some s /\ ZtRepA.gzh_cellsA m HA id s g)
  /\ obuf_cells0A m HA (ZtRepA.hkeyA id 1) (gzh_extra g) /\ obuf_cells0A m HA (ZtRepA.hkeyA id 2) (gzh_name g)
  /\ obuf_cells0A m HA (ZtRepA.hkeyA id 3) (gzh_comment g).
Definition hfpA (HA : Z -> option Z) (id : Z) (g : gz_header) (a : Z) : Prop :=
  exists r, In r (ZtRepA.head_rangesA HA (id, g)) /\ fst r <= a < fst r + snd r.
Definition bfitA (o : option (list Z)) (cap : Z) : Prop :=
  match o with None => True | Some l => 0 < cap <= Z.of_nat (length l) end.
Definition hfitA (h : gz_header) : Prop :=
  bfitA (gzh_extra h) (gzh_extra_max h) /\ bfitA (gzh_name h) (gzh_name_max h) /\ bfitA (gzh_comment h) (gzh_comm_max h).

 
Definition head_atA (HA : Z -> option Z) (ist : inflate_state) (hp : Z) : Prop :=
  if is_head ist =? 0 then hp = 0 else HA (is_head ist) = Some hp.



Definition infXA (BM : N -> option ablk3) (HA : Z -> option Z) (pv : Z) (ist : inflate_state) (outp ocap hp : Z)
    (hd : gz_header) (a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a \/ (outp <= a < outp + ocap)
  \/ (hp <> 0 /\ hfpA HA (is_head ist) hd a)
  \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a.

Section InfwStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  

  Definition infw_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z)
      (lo pv inp outp out_cap hp : Z) (inb : list Z) (ist : inflate_state) (hd : gz_header) (m : mem)
      (r : ((inflate_state * ZRet) * gz_header) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
    ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc'
       
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
       
      /\ LibRepA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
       
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) INFW_STACK_A
       
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ infXA (LibRepA.bmapA (d_blocks d) LBL) HA pv ist outp out_cap hp hd' a ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
       
      /\ -2^31 <= zr_rc zr < 2^31
      /\ Permutation (map fst nb ++ LibRepA.inf_blksA ist) (LibRepA.inf_blksA ist')
      /\ ZiRepA.srep_infA m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist'
      /\ zi_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                       (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
      /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
      /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
      /\ (hp <> 0 -> hrepA m' HA (is_head ist) hd')
       
      /\ InflateCarDef.CAR ist' /\ is_head ist' = is_head ist
      

      /\ ZtSyncA.bufs_keptA hd hd'.

  

  Definition inflate_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap hp : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
       
      A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo INFW_STACK_A ->
      bv_unsigned sp < 2^47 ->    
       
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
       
      uar_on psegs m -> shbase_ok psegs m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
      ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->    
      

      ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      pv mod 8 = 0 -> in_blocksA (LB ++ LBL) pv 112 ->
      A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      InflateCarDef.CAR ist ->
      zi_cursorsA m pv inp (zlength inb) outp out_cap ->
      

      bytes_at psegs m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      AddrAU.img_hi <= inp - 4 -> amem_rng (inp - 4) (zlength inb + 4) ->
      in_blocksA (LB ++ LBL) (inp - 4) (zlength inb + 4) ->
      (inp + zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      A_irwStmt.slice_okIA RNG m (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
      

      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp -> AddrAU.img_hi <= outp ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> rng RNG outp out_cap ->
      amem_rng outp out_cap ->    
      (0 < out_cap ->
         amem_rng outp out_cap /\ in_blocksA (LB ++ LBL) outp out_cap /\ A_irwStmt.slice_okIA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a
         /\ ~ (inp - 4 <= a < inp + zlength inb) /\ (hp <> 0 -> ~ hfpA HA (is_head ist) hd a)
         /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (LibRepA.inf_blksA ist) /\ LibRepA.bmapA (d_blocks d) LBL b = Some blk
                            /\ ab3_addr blk < outp < ab3_addr blk + ab3_size blk)) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      

      head_atA HA ist hp -> (hp <> 0 -> hrepA m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> hfitA hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepA.head_rangesA HA (is_head ist, hd)) ->
           in_blocksA (LB ++ LBL) (fst r) (snd r) /\ amem_rng (fst r) (snd r) /\ AddrAU.img_hi <= fst r
           /\ (fst r + snd r <= lo \/ bv_unsigned sp <= fst r) /\ A_irwStmt.slice_okIA RNG m (fst r) (snd r)) ->
      (is_head ist <> 0 -> ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, hfpA HA (is_head ist) hd a ->
           ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a
           /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
       
      shz0 psegs m INF_LENFIX_A 2048 -> shz0 psegs m INF_DISTFIX_A 128 -> shz psegs m INF_ORDER_A 38 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
       
      shz psegs m AddrAU.d_inflate_table__lbase 62 -> shz psegs m AddrAU.d_inflate_table__lext 62 -> shz0 psegs m AddrAU.d_inflate_table__dbase 64 -> shz0 psegs m AddrAU.d_inflate_table__dext 64 ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) s
        (infw_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp outp out_cap hp
           inb ist hd m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz A_INFLATE) fc None m (seg_rom psegs)).
End InfwStmt.
