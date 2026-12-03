(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SerializerFrameContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serU32AW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ser_gz_kind_SAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serbytesFW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
Section Calls.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable HSM : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
Variable FREL : FrameA.fake_release_a (AMalloc_iface.AHEAP AI).
Variable FLAG : FrameFlagA.fake_flag_a AI.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (BL : list ABase.ablock)
  (R : footprint) (S sp lo W : Z).
Let pre := gz_scalar_preSAU AI L st BL R S (shadow_of S) sp lo W.
Variables (ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
 (F : bvmap 5 word) (fc : bv 32).
Let ret y1 y5 y6 y7 a0 a1 a2 a3 a4 a5 a6 a7 y28 y29 y30 y31 m :=
  MS (mkR y1 (wz sp) gp (wz RATP_A) y5 y6 y7 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
    F (ret_pc ra) fc None m (seg_rom psegsAUS).
Definition result (P : mem -> Prop) (ms : machine_state) :=
 exists y1 y5 y6 y7 a0 a1 a2 a3 a4 a5 a6 a7 y28 y29 y30 y31 m,
  ms = ret y1 y5 y6 y7 a0 a1 a2 a3 a4 a5 a6 a7 y28 y29 y30 y31 m /\ P m.
Lemma u32 s m v : pre s m ->
  evtF psegsAUS R
    (result (fun m' => pre (s++DslState.ser_u32 v) m' /\
       munch (A_vnvA.vnv_entW L lo sp++[(S,S+20)]) m m' /\ wmono psegsAUS m m' /\ FrameA.fk_keep BL m m'))
    (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz S) (wz v) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_dsl_ser_u32) fc None m (seg_rom psegsAUS)).
Proof.
  intro PRE. unfold pre,gz_scalar_preSAU in PRE. do 29 (let H:=fresh in destruct PRE as [H PRE]).
  eapply (A_serU32AW.ser_u32A AI HSM FREL FLAG _ R L st BL S (shadow_of S) v sp lo W s m); try eassumption.
  intros. apply evtF_done. do 17 eexists. split; [reflexivity|].
  split; [unfold pre,gz_scalar_preSAU; repeat (split;[eassumption|]); eassumption|].
  repeat (split;[eassumption|]); eassumption.
Qed.
Local Opaque Z.to_nat.
Lemma byte s m P b : pre s m -> P mod 8=0 -> 0<P -> P+1<=2^47 -> P+1<=lo ->
  rw_cells psegsAUS m P [C1 b] -> rw_cells psegsAUS m (shadow_of P) [C1 (Z_to_bv 8 1)] ->
  rng R P 1 -> rng R (shadow_of P) 1 ->
  evtF psegsAUS R
    (result (fun m' => A_serU32A.scellsA m' S (s++[bv_unsigned b]) /\
       munch [(S,S+20);(sp-16,sp)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m'))
    (MS (mkR ra (wz sp) gp (wz RATP_A) t0 t1 t2 s0 s1 (wz S) (wz P) (wz 1) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_dsl_ser_bytes) fc None m (seg_rom psegsAUS)).
Proof.
  intros (S8 & SH & S47 & E & SS & SP32 & IMG & LA & ROOM & W0 & W32 & SPH & ST & MI & BASE & UA & UG & HA & BK & FK & TOP & SZ & FREE & ZS & SC & RST & RI & RFK & RS & RQS) P8 POS P47 PL B SB RP RSH.
  assert (NS : nshz P 1 = 1%nat) by (unfold nshz; replace (P+1-1) with P by lia;rewrite Z.sub_diag;reflexivity).
  assert (SH1 : shz psegsAUS m P 1).
  { exists 1. split; [unfold shz_last_ok;right;split; [lia|Z.div_mod_to_equations;lia]|].
    unfold shz_bytes. rewrite NS. exact (rw_cells_bytes_at _ _ _ _ SB). }
  set (k := Z.to_nat 4194304). assert (K : Z.of_nat k =4194304) by (unfold k;rewrite Z2Nat.id by lia;reflexivity).
  eapply evtF_cut.
  { eapply (A_serbytesFW.dsl_ser_bytes_specA R sp S P 1 (firstn k s) (if Prelim.zlength s<=?4194304 then 0 else 1) [b] lo m); try eassumption.
    - unfold Prelim.zlength; rewrite length_firstn; lia.
    - reflexivity.
    - exact (rw_cells_bytes_at _ _ _ _ B).
    - left;lia.
    - intros; auto.
    - lia.
    - left;lia.
    - right;lia.
    - eapply rng_sub;[exact RST|lia|lia].
    - intros _. rewrite NS. exact (conj RP RSH). }
  intros retm (y1 & y5 & y6 & y7 & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & SC' & _).
  apply evtF_done. exists y1,y5,y6,y7,v0,v1,v2,v3,v4,v5,v6,v7,y28,y29,y30,y31,m'.
  split;[reflexivity|]. split; [|auto]. unfold A_serU32A.scellsA.
  apply (A_serU32A.ser_cells_convA_K k m' S s [bv_unsigned b] 1); [exact K|reflexivity|lia|exact SC'].
Qed.
End Calls.
