(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout ZSLayout FillWinMem RomRead TreesRod.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface GzHeader DeflateState Trees TreeModel DeflateLz DeflateBlk Deflate DeflateGz FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require BtFrameFk6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require STower.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition GOT_ZERRMSG_A : Z := AddrAUS.a_deflate_3.
Definition ZMSG_SE_A : Z := AddrAUS.d_zutil____str__4.
Definition ZMSG_BE_A : Z := AddrAUS.d_zutil____str__7.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

 
Lemma zmsg_cellsA : forall m, DeflPremA.relro_noneA m ->
  cell s6a_segs m GOT_ZERRMSG_A 8 AddrAUS.d_z_errmsg
  /\ cell s6a_segs m (AddrAUS.d_z_errmsg + 32) 8 ZMSG_SE_A /\ cell s6a_segs m (AddrAUS.d_z_errmsg + 56) 8 ZMSG_BE_A.
Proof.
  intros m HR. unfold cell, GOT_ZERRMSG_A.
  split; [|split];
    rewrite (DeflPremA.relro_rdnA m) by (exact HR || (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_LO,
                                           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ARELRO_HI; lia));
    (etransitivity; [vm_compute; reflexivity|]); f_equal;
    apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity.
Qed.

 
Record DPTRSA (S : Z) (p : ds_ptrs) (zp : zs_ptrs) : Prop := {
  dpa_S : 0 < S;
  dpa_strm : 0 < p_strm p;
  dpa_in : 0 <= zp_in zp;
  dpa_za : 0 < zp_zalloc zp < 2 ^ 64;
  dpa_zf : 0 < zp_zfree zp < 2 ^ 64 }.

 
Definition gzx_bufA (o : option (list Z)) (E n : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => E = 0
  | Some l => 0 < E /\ E + n < 2 ^ 64 /\ cells s6a_segs m E 1 1 n (buf_get l)
              /\ (forall i, 0 <= i < n -> 0 <= buf_get l i < 256)
  end.

Definition gzx_strA (o : option (list Z)) (P : Z) (m : word -> option byte) : Prop :=
  match o with
  | None => P = 0
  | Some l => 0 < P /\ P + Z.of_nat (DeflPremA.nul_lenA l) + 1 < 2 ^ 64
              /\ cells s6a_segs m P 1 1 (Z.of_nat (DeflPremA.nul_lenA l) + 1) (buf_get l)
              /\ (forall i, 0 <= i <= Z.of_nat (DeflPremA.nul_lenA l) -> 0 <= buf_get l i < 256)
  end.

 
Definition gzx_cellsA (m : word -> option byte) (G E N C : Z) (h : gz_header) : Prop :=
  0 < G /\ G + 80 <= 2 ^ 64 /\ G mod 8 = 0
  /\ cell s6a_segs m G 4 (gzh_text h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_text h < 2 ^ 31
  /\ cell s6a_segs m (G + 8) 8 (gzh_time h) /\ 0 <= gzh_time h < 2 ^ 64
  /\ cell s6a_segs m (G + 20) 4 (gzh_os h mod 2 ^ 32)
  /\ cell s6a_segs m (G + 24) 8 E /\ 0 <= E < 2 ^ 64
  /\ cell s6a_segs m (G + 32) 4 (gzh_extra_len h) /\ 0 <= gzh_extra_len h < 2 ^ 32
  /\ cell s6a_segs m (G + 40) 8 N /\ 0 <= N < 2 ^ 64
  /\ cell s6a_segs m (G + 56) 8 C /\ 0 <= C < 2 ^ 64
  /\ cell s6a_segs m (G + 68) 4 (gzh_hcrc h mod 2 ^ 32) /\ -2 ^ 31 <= gzh_hcrc h < 2 ^ 31
  /\ gzx_bufA (gzh_extra h) E (Z.land (gzh_extra_len h) 65535) m
  /\ gzx_strA (gzh_name h) N m /\ gzx_strA (gzh_comment h) C m.

 
Definition gzx_rcellsA : list (Z * Z) := [(0, 4); (8, 8); (20, 4); (24, 8); (32, 4); (40, 8); (56, 8); (68, 4)].



Definition gzx_regionsA (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K : Z) (L : ABase.alayout)
    : franges :=
  [(sp - K, K); (S, ds6a_SIZE); (p_window p, 2 * ds_w_size ds); (p_prev p, 2 * ds_w_size ds);
   (p_head p, 2 * ds_hash_size ds); (p_pending_buf p, ds_lit_bufsize ds * 4); (p_strm p, zsl_SIZE);
   (zp_out zp, Z.of_nat (length (cs_out_rev (ds_strm ds))) + cs_avail_out (ds_strm ds))] ++ FrameA.fake_out L.

Definition gzx_apartA (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K : Z) (L : ABase.alayout)
    (G E N C : Z) (h : gz_header) : Prop :=
  (forall o w, In (o, w) gzx_rcellsA -> disj_franges (gzx_regionsA S p zp ds sp K L) (G + o) w)
  /\ (E <> 0 -> disj_franges (gzx_regionsA S p zp ds sp K L) E (Z.land (gzh_extra_len h) 65535))
  /\ (forall l, gzh_name h = Some l ->
        disj_franges (gzx_regionsA S p zp ds sp K L) N (Z.of_nat (DeflPremA.nul_lenA l) + 1))
  /\ (forall l, gzh_comment h = Some l ->
        disj_franges (gzx_regionsA S p zp ds sp K L) C (Z.of_nat (DeflPremA.nul_lenA l) + 1))
  /\ (E <> 0 -> E + 1 <= sp - K \/ sp <= E).



Definition fakeA (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K : Z) (L : ABase.alayout)
    (LB : list ABase.ablock) : Prop :=
  amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\ ABase.al_fake L mod 8 = 0 /\ IMG6A_HI <= ABase.al_fake L
  /\ Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r) (zr_regions_ns K S sp p zp ds)
  /\ fake_okA L LB (p_strm p, zsl_SIZE).

 
Definition deflate_run6agF
    (AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop)
    (ROM : (word -> option byte) -> Prop) (K : Z)
    (SAFEG : gz_header -> deflate_state -> Z -> Prop) : Prop :=
  forall (RNG : footprint) (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock)
         (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state)
         (flush : Z) (ra : word) (sp : Z) (regs : bvmap 5 word) (gzh : gz_header) (E N C : Z),
     
    BtFrameFk6a.stack_malloc_run6aPFk AHEAPa 1 -> FrameA.fake_release_a AHEAPa ->
     
    DKHA ROM mem S p zp ds flush ra sp K 0 -> DKF RNG K S sp p zp ds ->
     
    DPTRSA S p zp -> 0 < zp_in zp \/ cs_avail_in (ds_strm ds) = 0 ->
    zp_msg zp (MSG_ERR Z_STREAM_ERROR) = ZMSG_SE_A -> zp_msg zp (MSG_ERR Z_BUF_ERROR) = ZMSG_BE_A ->
     
    TreesApiF6a.trees_tab_shz mem -> DeflPremA.dcfg_okA mem -> ShadowWrA.stk_shw s6a_segs mem sp K ->
     
    AHEAPa L RNG st LB mem -> AFake_iface.afake_rng L RNG -> getr regs 4 = zw RTlsA.RATP_A ->
    RunConst.ATOP + 4096 + K <= sp -> sp <= ABase.al_top L ->
    lz_apart_fake L LB S p zp ds -> lz_live LB S p zp ds ->
     
    fakeA S p zp ds sp K L LB -> DeflKitA6a.rwin mem (p_head p) (2 * ds_hash_size ds) -> DeflKitA6a.rwin mem S dsl_SIZE ->
     
    rng RNG (ShadowA.shadow_of (sp - K)) (Z.of_nat (ShadowA.nshz (sp - K) K)) ->
     
    (ds_gzhead ds <> 0 -> gzx_cellsA mem (ds_gzhead ds) E N C gzh
                          /\ gzx_apartA S p zp ds sp K L (ds_gzhead ds) E N C gzh
                          /\ DeflPremA.gzx_shA mem RNG (ds_gzhead ds) E N C gzh) ->
    SAFEG gzh ds flush ->
    getr regs 10 = zw (p_strm p) -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
    exists R m',
      mstepsF s6a_segs RNG (mkst regs (zw AddrAUS.f_deflate) mem s6a_rom) (mkst R ra m' s6a_rom)
      /\ ZR6a m' S p zp (fst (deflate_core_g gzh ds flush)) /\ AF6a S p zp ds sp K 0 m'
      /\ getr R 10 = zw (snd (deflate_core_g gzh ds flush))
      /\ getr R 2 = zw sp
      /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
      /\ agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush))))))
                    ++ FrameA.fake_out L) mem m'
      /\ rod6a m'
      /\ ROM m'
      /\ (forall x, mem x <> None -> m' x <> None)
      /\ lzk ds (fst (deflate_core_g gzh ds flush))
      /\ AHEAPa L RNG st LB m'
      /\ getr R 1 = ra
       
      /\ FrameA.fk_keep_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core_g gzh ds flush)))))))
                            LB mem m'.

End FXG.
