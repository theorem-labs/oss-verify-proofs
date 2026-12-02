(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdParamsAv0I.v by           's relabel_a1 + repath_a1 (base md5         ); one hand row, module paths only: ZdDfactsWAU / ZdDfactsWGAU re-pointed from the         path D17b.DU.Zd (repath_a1 never moves D17b.DU paths) to their r2 home D17b.DUA.Tr2.DU.Zd (         's published texts,         's homes       ); BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(* g-residue (arm 4 at the instance,                     /           item 4;           ): ZdParamsA14's Section law
   AV0_PA, closed. The inner deflate(strm, Z_BLOCK) at next_in = NULL (input []) leaves avail_in = 0:
   - avail_out = 0 (oc = 0): deflate_core_g returns at one of its first three checks, each of which keeps the call's
     stream but its msg (core_g_ao0);
   - oc <> 0, gzhead = 0: W4's ZdDfactsWAU.dfactsGA_W0, whose zpost_ok at input [] gives avail_in = 0 (the same steps
     as ZdParamsA14.av0_of_dfactsP);
   - oc <> 0, gzhead <> 0: W4's ZdDfactsWGAU.dfactsGA_WG, which takes the extra field's bytes (BYX, the premise
     ZdZbTopU.zblk0_ok takes; AV0_PA r2 carries it). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateGz DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflW4A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflInstA DeflTopWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.DU.Zd Require ZdDfactsWAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.DU.Zd Require ZdDfactsWGAU.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** with no room in the output, deflate() returns before it reads anything: avail_in is the call's *)
Lemma core_g_ao0 : forall gzh s flush, cs_avail_out (ds_strm s) = 0 ->
  cs_avail_in (ds_strm (fst (DeflateGz.deflate_core_g gzh s flush))) = cs_avail_in (ds_strm s).
Proof.
  intros gzh s flush AO. unfold DeflateGz.deflate_core_g.
  destruct (deflateStateCheck s || Z.ltb Z_BLOCK flush || Z.ltb flush 0); [reflexivity|].
  destruct (Z.eqb (ds_status s) FINISH_STATE && negb (Z.eqb flush Z_FINISH)); [reflexivity|].
  rewrite AO. reflexivity.
Qed.

(** AV0_PA (ZdParamsA14 r2), word for word *)
Theorem av0_paI : forall za zf hdr (m : word -> option byte) (L : N -> option ablk3) HA pv z ds gzh oc,
  ZdRepA.srep_defA_hz za zf hdr m L HA pv z ds -> DeflateHdrpDef.HDRP gzh ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= ZIface.zlength l)) ->
  (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
  0 <= oc < 2^31 -> ZArmsD.dslp_deflate_bad gzh ds 0 oc Z_BLOCK = false ->
  cs_avail_in (ds_strm (fst (DeflateGz.deflate_gm gzh ds (mkZCall [] oc z) Z_BLOCK))) = 0.
Proof.
  intros za zf hdr m L HA pv z ds gzh oc SR HD _ BYX OC _.
  assert (GF : forall s, fst (DeflateGz.deflate_gm gzh s (mkZCall [] oc z) Z_BLOCK)
                         = fst (DeflateGz.deflate_core_g gzh (set_strm s (cstrm_of_call (mkZCall [] oc z))) Z_BLOCK)).
  { intros s. unfold DeflateGz.deflate_gm. cbv zeta.
    destruct (DeflateGz.deflate_core_g gzh (set_strm s (cstrm_of_call (mkZCall [] oc z))) Z_BLOCK); reflexivity. }
  destruct (Z.eq_dec oc 0) as [O0 | ON].
  { subst oc. rewrite GF. rewrite core_g_ao0 by reflexivity. reflexivity. }
  pose proof SR as (ds0 & DQ0 & (S & p & gh & SA0) & _).
  assert (FL : Z_NO_FLUSH <= Z_BLOCK <= Z_BLOCK) by (unfold Z_NO_FLUSH, Z_BLOCK; lia).
  assert (IL : zlength (@nil Z) < 2^31) by (change (zlength (@nil Z)) with 0; lia).
  assert (DF : exists ds', ZdDeflW4A.dfactsGA (DeflTopWA.SAFEW DeflInstA.CSAFEA) gzh gh ds ds' (mkZCall [] oc z)
                                               Z_BLOCK).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | GN].
    - destruct (ZdDfactsWAU.dfactsGA_W0 za zf hdr m L HA pv z ds ds0 S p gh gzh [] oc Z_BLOCK SR DQ0 SA0 HD G0
                  (Forall_nil _) IL OC FL ON) as (ds' & _ & _ & DFA).
      exists ds'. exact DFA.
    - destruct (ZdDfactsWGAU.dfactsGA_WG za zf hdr m L HA pv z ds ds0 S p gh gzh [] oc Z_BLOCK SR DQ0 SA0 HD GN
                  (BYX GN) (Forall_nil _) IL OC FL ON) as (ds' & _ & _ & DFA).
      exists ds'. exact DFA. }
  destruct DF as (ds' & (_ & _ & _ & EQD & ZP & _)).
  pose proof (ZdTwinU.DEQs_f _ _ EQD) as F2. do 44 (destruct F2 as (_ & F2)). rewrite <- F2.
  rewrite GF. destruct ZP as ((NI0 & AI0 & EIN) & _). cbn [zc_input] in EIN. change (zlength (@nil Z)) with 0 in EIN.
  lia.
Qed.
