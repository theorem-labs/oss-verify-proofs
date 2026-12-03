(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflBlkApiF6a to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6S/DeflBlkApi6.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FakeOkA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.



Abbreviation fake_okA := FakeOkA.fake_okA (only parsing).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.



Definition lz_wregions (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(S, dsl_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds); (p_head p, 2 * ds_hash_size ds);
   (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))].

 
Definition lz_wregions_ns (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(S, dsl_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds); (p_head p, 2 * ds_hash_size ds);
   (p_pending_buf p, ds_lit_bufsize ds * 4);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))].

 
Definition lz_apart_fake (L : ABase.alayout) (LB : list ABase.ablock) (S : Z) (p : ds_ptrs) (zp : zs_ptrs)
    (ds : deflate_state) : Prop :=
  Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r) (lz_wregions_ns S p zp ds)
  /\ fake_okA L LB (p_strm p, zsl_SIZE).

 
Definition zr_regions_ns (K S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : list (Z * Z) :=
  [(sp - K, K); (S, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.DS6.ds6_SIZE); (p_window p, 2 * ds_w_size ds);
   (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds));
   (zp_in zp, arr_len (cs_input (ds_strm ds)))].



Definition lz_live (LB : list ABase.ablock) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) : Prop :=
  Forall (fun r => snd r = 0 \/ exists b, In b LB /\ ABase.ab_addr b <= fst r /\ fst r + snd r <= ABase.ab_addr b + ABase.ab_size b)
         (lz_wregions S p zp ds)
  /\ (forall b, In b LB -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)).

Definition lz_contract6aF
           (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
           (ROM : (word -> option byte) -> Prop) (entry K : Z)
           (f : deflate_state -> Z -> deflate_state * block_state)
           (SAFE : deflate_state -> Z -> Prop) : Prop :=
  forall (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
         (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word),
     
    BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1 -> FrameA.fake_release_a AHEAPa ->
     
    DKHA ROM mem S p zp ds flush ra sp K 0 -> DKF RNG K S sp p zp ds -> SAFE ds flush ->
     
    TreesApiF6a.trees_tab_shz mem -> DeflPremA.relro_noneA mem -> ShadowWrA.stk_shw s6a_segs mem sp K ->
     
    AHEAPa L RNG st LB mem -> AFake_iface.afake_rng L RNG -> getr regs 4 = zw RTlsA.RATP_A ->
    RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L ->
    lz_apart_fake L LB S p zp ds -> lz_live LB S p zp ds ->
     
    DeflKitA6a.rwin mem S dsl_SIZE ->
     
    (zp_in zp + arr_len (cs_input (ds_strm ds)) <= ABase.al_fake L
     \/ ABase.al_fake L + AFake_iface.FAKESZ <= zp_in zp) ->
     
    rng RNG (ShadowA.shadow_of (sp - K)) (Z.of_nat (ShadowA.nshz (sp - K) K)) ->
     
    TreesRodA6a.trees_rod_clearA mem ->
     
    AFake_iface.afake_geom L ->
    getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw entry) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ ZR6a m' S p zp (fst (f ds flush)) /\ AF6a S p zp ds sp K 0 m'
      /\ getr R 10 = zw (bs_code (snd (f ds flush)))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (f ds flush)))))) ++ FrameA.fake_out L)
                   mem m'
      /\ rod6a m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (f ds flush))
      /\ AHEAPa L RNG st LB m'
       
      /\ FrameA.fk_keep_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (f ds flush)))))))
                            LB mem m'.

End FXG.
