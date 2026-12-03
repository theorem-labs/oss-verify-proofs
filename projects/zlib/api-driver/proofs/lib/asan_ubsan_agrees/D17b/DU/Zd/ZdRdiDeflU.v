(*              (the RDI text's deflate() row, item (b),           ): RDI_DEFLATE PROVED for RDI r2. deflate() keeps
   ZdRdiDefU.dsk_rdi:
   - at gzhead 0 (no header state: HDRP), dwf / DI / HWI / DADLER2 of the result from ZdRdiDefl0U.rdi0_deflate (efl's
     deflate_DI and        's deflate_m_rel_any);
   - with a header record, DIG from ZdDeflInvG12U.DIG_deflate_gm, HWI and "wrap 2 unless FINISH" from
     ZdRdiDeflGU.gz_post, |wrap| = 2 from ZdHdrpApiU.wr_deflate_gm, and the 32-bit adler from ZdRdiDeflAU.adler_gz
     (the canon clause is vacuous at |wrap| = 2);
   - LF2'' from ZdRdiDeflLfU: a result with last_flush = -2 has the input's LF fields (lf2_frame).
   gzhead itself is kept (ZtKeepD), so the two cases are the result's too. Every lemma used reads DI through its
   statement only, so part A's slack (       's A1, inside di_syms) leaves this proof's text unchanged.
   Model level, image free.
   r3 (RDI r3, LZ0s in place of LF2''): the last conjunct by ZdRdiLz0eU.lz0s_deflate_gm, from the input's di_bs /
   di_maslow and the result's di_slow (DI at gzhead 0, DI of r_hn with a record: r_hn keeps the lazy fields). *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState DeflateInv DeflateGz RefDeflateRel DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHdrpDef DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDeflStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefl0U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflAU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvGU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvG12U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdHdrpApiU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiLz0eU.
Import ListNotations.
Local Open Scope Z_scope.

(** r3: the lazy-field facts LZ0s's frame reads off DI (di_bs, di_maslow, di_slow) *)
Definition dlazy (s : deflate_state) : Prop :=
  ds_block_start s <= ds_strstart s /\ (ds_match_available s <> 0 -> ZdRdiDefU.r_slowlz s)
  /\ (ZdRdiDefU.r_slowlz s -> MIN_MATCH <= ds_match_length s -> ds_match_length s <= ds_lookahead s + 1).

Lemma dlazy_DI : forall s, DI s -> dlazy s.
Proof.
  intros s (_ & I). unfold dlazy, ZdRdiDefU.r_slowlz.
  pose proof (di_bs _ _ _ _ I) as B. pose proof (di_maslow _ _ _ _ I) as M.
  split; [exact B |]. split; [exact M |].
  intros (L & Z) ML. exact (proj2 (proj2 (di_slow _ _ _ _ I eq_refl L Z ML))).
Qed.

Lemma dlazy_hn : forall s, dlazy (ZdRdiDefU.r_hn s) -> dlazy s.
Proof.
  intros s H. unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in H.
  destruct (ZdRdiDefU.r_hz s); destruct s; exact H.
Qed.

(** r_hn keeps lit_bufsize *)
Lemma lbs_hn : forall s, ds_lit_bufsize (ZdRdiDefU.r_hn s) = ds_lit_bufsize s.
Proof.
  intros s. unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg.
  destruct (ZdRdiDefU.r_hz s); destruct s; reflexivity.
Qed.

(**           (G09 speed,     ): FG's DIG (ZdDeflInvGU, over hn) and dsk_rdi's r_DIG (ZdRdiDefU, over r_hn) are the same
    definition twice. Converting them at deflate_gm's result cost 18.8 + 17.9 s u in rdi_deflate_ok and 39 s at its Qed;
    at an abstract state the conversion is immediate. *)
Lemma DIG_r : forall s, ZdDeflInvGU.DIG s -> ZdRdiDefU.r_DIG s.
Proof. intros s H. exact H. Qed.

Theorem rdi_deflate_ok : ZdRdiDeflStmtU.RDI_DEFLATE.
Proof.
  unfold ZdRdiDeflStmtU.RDI_DEFLATE.
  intros gzh ds z inb out_cap f R4 RD TI TO DT BYR IL OC FL GB HD HNUL BYX.
  destruct RD as (DW & D0 & DG & HW & AD & LF).
  assert (ZC : zcall_ok (mkZCall inb out_cap z)).
  { unfold zcall_ok. cbn [zc_strm zc_avail_out zc_input]. destruct AD as (A0 & _).
    split; [repeat split; lia |]. split; [lia |]. split; [lia | exact BYR]. }
  assert (HF : 0 <= f < 16) by (unfold Z_NO_FLUSH, Z_TREES in FL; lia).
  pose proof (ZdRdiDeflAU.gzhead_gm gzh ds (mkZCall inb out_cap z) f) as GH.
  (* r3: LZ0s of the result, from the input's and the result's lazy-field facts *)
  assert (LZ : dlazy ds -> dlazy (fst (deflate_gm gzh ds (mkZCall inb out_cap z) f)) ->
               ZdRdiDefU.r_lz0s (fst (deflate_gm gzh ds (mkZCall inb out_cap z) f))).
  { intros (B & M & _) (_ & _ & DS). exact (ZdRdiLz0eU.lz0s_deflate_gm gzh ds _ f LF B M DS). }
  unfold ZdRdiDefU.dsk_rdi.
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G | G].
  - (* no header record: no header state either (HDRP) *)
    destruct HD as (_ & HR & _).
    assert (N : forall st, (st = EXTRA_STATE \/ st = NAME_STATE \/ st = COMMENT_STATE \/ st = HCRC_STATE) ->
                  ds_status ds <> st) by (intros st Hst E; subst st; exact (HR Hst G)).
    pose proof (ZdRdiDefl0U.rdi0_deflate gzh ds (mkZCall inb out_cap z) f G
                  (N _ (or_introl eq_refl)) (N _ (or_intror (or_introl eq_refl)))
                  (N _ (or_intror (or_intror (or_introl eq_refl)))) (N _ (or_intror (or_intror (or_intror eq_refl))))
                  (DW G) (D0 G) HW ZC HF AD) as (DW1 & DI1 & HW1 & AD1).
    pose proof (LZ (dlazy_DI ds (D0 G)) (dlazy_DI _ DI1)) as LZ1.
    refine (conj (fun _ => DW1) (conj (fun _ => DI1) (conj _ (conj HW1 (conj AD1 LZ1))))).
    intros G1. exfalso. apply G1. rewrite GH. exact G.
  - (* a header record *)
    destruct (DG G) as (DGs & W & W2).
    assert (HP : 512 <= ds_lit_bufsize ds * 4).
    { pose proof (ZdRdiDefl0U.pbl_DI _ (proj1 DGs)) as P. rewrite lbs_hn in P. exact P. }
    pose proof (ZdRdiDeflGU.gz_post gzh ds (mkZCall inb out_cap z) f HW HP DGs G W ZC AD HF (BYX G)) as (HW1 & W1).
    pose proof (ZdDeflInvG12U.DIG_deflate_gm gzh ds (mkZCall inb out_cap z) f (BYX G) DGs G W HP ZC AD) as DG1.
    pose proof (ZdRdiDeflAU.adler_gz gzh ds (mkZCall inb out_cap z) f (BYX G) DGs G W HP ZC AD) as A1.
    pose proof (ZdHdrpApiU.wr_deflate_gm gzh ds (mkZCall inb out_cap z) f) as WR.
    assert (W3 : ds_wrap (fst (deflate_gm gzh ds (mkZCall inb out_cap z) f)) = 2 \/
                 ds_wrap (fst (deflate_gm gzh ds (mkZCall inb out_cap z) f)) = -2) by lia.
    pose proof (DIG_r _ DG1) as DG1r.   (*            r_DIG syntactically, for dlazy_hn and dsk_rdi *)
    pose proof (LZ (dlazy_hn ds (dlazy_DI _ (proj1 DGs))) (dlazy_hn _ (dlazy_DI _ (proj1 DG1r)))) as LZ1.
    refine (conj _ (conj _ (conj (fun _ => conj DG1r (conj W1 W3)) (conj HW1 (conj (conj A1 _) LZ1))))).
    + intros G1. exfalso. apply G. rewrite <- GH. exact G1.
    + intros G1. exfalso. apply G. rewrite <- GH. exact G1.
    + intros W4. exfalso. lia.
Qed.
