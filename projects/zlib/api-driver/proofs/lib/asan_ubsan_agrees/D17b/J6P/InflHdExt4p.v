(*         (P2-E13,           ): the P twin of                  (          /           , E13;                            
   over        's rename draft): EXTRA with a gz_header on the dsl plain image, + 0xf74 .. + 0x1114 when
   bytes are taken. No extra buffer or len >= max: InflHdExt1's walks, memory and header untouched. Otherwise the memcpy
   (memcpy_run6p, as STORED takes it) writes the n = ex_n input bytes at extra + len, then InflHdExt2p.exh_ret; LMEM / RETC
   hold across the write (it is inside the header's footprint, far from the call's regions) and the header is ex_g. *)
(*             (              ,      speed fix,           ; statements unchanged, proof text only): in exh_to1720 the
   far6_hfp offimg side goal clears the context down to its six facts before `unfold offimg in *` (19 s u lia before);
   exh_to1720 pinned Proof using fx v C MEMCPY (its arity as built in      ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvKit InflateInvRun GzHeader InflateHead InflatePHead ZChkAdl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import IS6hp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Check1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflA_Check2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExtMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflGzExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd0p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHd2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExtMp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflHdExt3p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma exh_zlength_upd : forall (l src : list Z) k, 0 <= k -> k + zlength src <= zlength l ->
  zlength (buf_upd l k src) = zlength l.
Proof. intros l src k Hk Hn. unfold zlength, buf_upd in *. rewrite exh_upd_len by lia. reflexivity. Qed.

(** memcpy's n: positive, at most copy, and len + n at most max *)
Lemma exh_n_bounds : forall s copy g, 0 < copy < 2 ^ 31 -> wrap32 (gzh_extra_len g - is_length s) < gzh_extra_max g ->
  gzh_extra_max g < 2 ^ 16 ->
  0 < ex_n s copy g <= copy /\ wrap32 (gzh_extra_len g - is_length s) + ex_n s copy g <= gzh_extra_max g.
Proof.
  intros s copy g Hc Hl Hm. unfold ex_n. cbv zeta.
  pose proof (wrap32_range (gzh_extra_len g - is_length s)) as R.
  rewrite (wrap32_id (wrap32 (gzh_extra_len g - is_length s) + copy)) by lia.
  destruct (Z.ltb_spec (gzh_extra_max g) (wrap32 (gzh_extra_len g - is_length s) + copy)); lia.
Qed.

Section ExtTo.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis MEMCPY : memcpy_run6p.

  (** the memory and the header untouched *)
  Ltac exh_close Hms HE G12 :=
    split; [exact Hms|]; split; [exact HE|]; split; [exact G12|]; split; [lia|]; split; [assumption|];
    split; [assumption|]; split; [assumption|]; split; [assumption|]; split; [assumption|];
    split; [intros; reflexivity|]; split; [intros; assumption|]; intros; assumption.

  Lemma exh_to1720 : forall s c r R M hb g,
    Z.land (is_flags s) 1024 <> 0 -> ex_copy s r <> 0 -> cv_hd v <> 0 -> hctx6 v hb g -> hrep6 M (cv_hd v) hb g ->
    0 <= is_length s < 2 ^ 32 ->
    LMEM v (mkW s c r) M -> RETC v (mkW s c r) M -> LFIX v R -> LVARS v (mkW s c r) R ->
    RINV (cv_NI v) (cv_NO v) r -> CINV (cv_NI v) (cv_NO v) c ->
    exists R1 M1 F,
      msteps DPImg.psegs (mkst R (Z_to_bv 64 (addr! (AddrP.f_inflate + 0xf6c))) M s6p_rom)
                      (mkst R1 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x110c))) M1 s6p_rom)
      /\ EXR v r (ex_copy s r) R1 /\ getr R1 12 = zw F /\ 0 <= F < 2 ^ 64 /\ Z.land F 512 = Z.land (is_flags s) 512
      /\ LMEM v (mkW s c r) M1 /\ RETC v (mkW s c r) M1
      /\ hrep6 M1 (cv_hd v) hb (ex_g s c r (ex_copy s r) g) /\ hctx6 v hb (ex_g s c r (ex_copy s r) g)
      /\ (forall x : word, ~ hfp6 (cv_hd v) hb g (bv_unsigned x) -> M1 x = M x) /\ (forall x, M x <> None -> M1 x <> None)
      /\ (forall x, hfp6 (cv_hd v) hb (ex_g s c r (ex_copy s r) g) x -> hfp6 (cv_hd v) hb g x).
  Proof using fx v C MEMCPY.
    intros s c r R M hb g Hf Hc Hhd HC HR Hlr HM HRC HF HV RI CI.
    pose proof (Z.mod_pos_bound (is_flags s) (2 ^ 32) ltac:(lia)) as Hflr.
    assert (HF9 : Z.land (is_flags s mod 2 ^ 32) 512 = Z.land (is_flags s) 512) by (apply exh_land_mod_k; lia).
    destruct (gzh_extra g) as [l|] eqn:Ex.
    2: { (* no extra buffer *)
      destruct (exh_none v C s c r R M hb g Hf Hc Hhd HR Ex Hlr HM HF HV RI) as (R1 & Hms & HE & G12).
      rewrite (exh_g_none s c r (ex_copy s r) g Ex).
      exists R1, M, (is_flags s mod 2 ^ 32). exh_close Hms HE G12. }
    pose proof HC as HC0. destruct HC0 as (HCf & S1 & S2 & S3 & F1 & F2 & F3 & P1 & P2 & P3).
    rewrite Ex in S1, F1, P1, P2. cbn [obuf_fit obuf_sep] in F1.
    destruct (Z.ltb_spec (wrap32 (gzh_extra_len g - is_length s)) (gzh_extra_max g)) as [SM | BG].
    2: { (* len >= max *)
      destruct (exh_big v C s c r R M hb g l Hf Hc Hhd HR Ex F1 BG Hlr HM HF HV RI) as (R1 & Hms & HE & G12).
      rewrite (exh_g_big s c r (ex_copy s r) g l Ex BG).
      exists R1, M, (is_flags s mod 2 ^ 32). exh_close Hms HE G12. }
    (* len < max: the memcpy *)
    destruct (exh_call v C s c r R M hb g l Hf Hc Hhd HR Ex F1 SM Hlr HM HF HV RI)
      as (R1 & Hms1 & HE1 & G1 & G10 & G11 & G12).
    pose proof HR as HR0. destruct HR0 as (Hh0 & Hhal & Hh80 & Hhoff & Hhmap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                           & Rtime & Rxl & Rxm & _ & _ & _ & _ & _ & _ & _ & Bx & _ & _).
    rewrite Ex in Bx. cbn [obuf6] in Bx. destruct Bx as (Bp0 & Bp1 & Bp2 & Bpoff & Bpf & Bpc & Bpm).
    pose proof HM as HM0. open_ictx C. open_lmem HM0. open_rinv RI. open_cinv CI. unfold mapped in *.
    set (copy := ex_copy s r) in *.
    assert (Hcp : 0 < copy <= ir_have r) by (subst copy; unfold ex_copy in *; destruct (Z.ltb_spec (ir_have r) (is_length s)); lia).
    set (len := wrap32 (gzh_extra_len g - is_length s)) in *.
    pose proof (wrap32_range (gzh_extra_len g - is_length s)) as Rlen. fold len in Rlen.
    assert (Hxm : gzh_extra_max g < 2 ^ 16) by (unfold zlength in *; lia).
    destruct (exh_n_bounds s copy g ltac:(lia) SM Hxm) as (Hn0 & Hn1). fold len in Hn1.
    set (k := ex_n s copy g) in *.
    set (n := Z.to_nat k).
    assert (Hn : Z.of_nat n = k) by (subst n; apply Z2Nat.id; lia).
    set (bs := cbytes (arr_get (ic_input c)) (ir_next r) n).
    assert (Hlb : length bs = n) by (subst bs; apply cbytes_length).
    pose proof (cells_rdn_bytes DPImg.psegs M (cv_I0 v) (cv_NI v) (arr_get (ic_input c)) (ir_next r) n Minp
                  ltac:(lia) ltac:(rewrite Hn; lia) ltac:(lia) ltac:(lia)) as Hsrc.
    set (dst := hb_x hb + len).
    assert (Hin_fp : forall x, dst <= x < dst + k -> hfp6 (cv_hd v) hb g x).
    { intros x Hx. unfold hfp6. right. left. rewrite Ex. cbn [obuf_in]. unfold zlength in *. subst dst. lia. }
    assert (Hdisj : dst + Z.of_nat n <= cv_I0 v + ir_next r \/ cv_I0 v + ir_next r + Z.of_nat n <= dst).
    { rewrite Hn. destruct (Z_le_gt_dec (dst + k) (cv_I0 v + ir_next r)) as [D | D]; [left; exact D|].
      destruct (Z_le_gt_dec (cv_I0 v + ir_next r + k) dst) as [D' | D']; [right; exact D'|]. exfalso.
      destruct (HCf (Z.max dst (cv_I0 v + ir_next r)) ltac:(apply Hin_fp; lia)) as (_ & _ & _ & N & _). apply N. lia. }
    destruct (MEMCPY M R1 dst (cv_I0 v + ir_next r) n bs (zw (addr! (AddrP.f_inflate + 0x10f4))) Hsrc
               ltac:(subst dst; lia) ltac:(rewrite Hn; subst dst; unfold zlength in *; lia) ltac:(lia) ltac:(rewrite Hn; lia) Hdisj)
      as (R2 & Hms2 & _ & Hfr2).
    { rewrite Hn. intros x Hx. apply Bpm. subst dst. unfold zlength in *. lia. }
    { apply ret_ok_lit; [lia | reflexivity]. }
    { exact G1. }
    { exact G10. }
    { exact G11. }
    { change (reg_get R1 12) with (getr R1 12). rewrite G12, Hn. reflexivity. }
    set (M2 := wbytes M (zw dst) bs).
    assert (Hag : agree_out [(dst, k)] M M2).
    { subst M2. apply agree_out_wbytes; [apply agree_out_refl | subst dst; lia | rewrite Hlb, Hn; subst dst; unfold zlength in *; lia |].
      intros a Ha. rewrite Hlb, Hn in Ha. cbn. lia. }
    assert (Hg : forall a, M a <> None -> M2 a <> None) by (intros a Ha; subst M2; apply wbytes_grows, Ha).
    assert (Hfar : far6 v [(dst, k)]).
    { apply (far6_hfp v hb g M _ HC HR).
      - intros x Hx. cbn in Hx. apply Hin_fp. lia.
      - (*       offimg is a disjunction; keep only the facts this goal uses before unfolding it (was 19 s u) *)
        intros x Hx. cbn in Hx. clear - Hx Bpoff Hn0 Hn1 F1 Rlen. unfold offimg in *. unfold zlength in *. subst dst. lia. }
    assert (Hput : 0 <= ir_put r <= cv_NO v) by lia.
    pose proof (LMEM_agree_far v C _ s c r M M2 HM Hput Hfar Hag Hg) as HM2.
    pose proof (RETC_agree_far v C _ _ M M2 HRC Hfar Hag) as HRC2.
    assert (HE2 : EXRc v r copy R2).
    { destruct HE1 as (Q2 & Q25 & Q21 & Q24 & Q19 & Q3 & Q4 & Q9 & Q18 & Q8 & Q22 & Q23 & Q26 & Q27).
      unfold EXRc.
      rewrite (Hfr2 (2%bv : reg) eq_refl), (Hfr2 (8%bv : reg) eq_refl), (Hfr2 (22%bv : reg) eq_refl), (Hfr2 (25%bv : reg) eq_refl),
        (Hfr2 (20%bv : reg) eq_refl), (Hfr2 (3%bv : reg) eq_refl), (Hfr2 (4%bv : reg) eq_refl), (Hfr2 (18%bv : reg) eq_refl),
        (Hfr2 (19%bv : reg) eq_refl), (Hfr2 (9%bv : reg) eq_refl), (Hfr2 (23%bv : reg) eq_refl), (Hfr2 (24%bv : reg) eq_refl),
        (Hfr2 (27%bv : reg) eq_refl), (Hfr2 (26%bv : reg) eq_refl).
      repeat match goal with |- _ /\ _ => split end; assumption. }
    destruct (exh_ret v C s c r copy R2 M2 HM2 RI ltac:(lia) HE2) as (R3 & Hms3 & HE3 & G12').
    assert (EG : ex_g s c r copy g = gzh_set_extra g (Some (buf_upd l len (bZ bs)))).
    { rewrite (exh_g_call s c r copy g l Ex SM). fold len k. do 3 f_equal. subst bs.
      rewrite (bZ_cbytes (ic_input c) (ir_next r) n), Hn; [reflexivity|].
      intros i Hi. apply Cinb. lia. }
    assert (Ezl : zlength (buf_upd l len (bZ bs)) = zlength l).
    { apply exh_zlength_upd; [lia|]. unfold zlength, bZ. rewrite length_map, Hlb, Hn. unfold zlength in *. lia. }
    exists R3, M2, (szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64). rewrite EG.
    split.
    { apply (msteps_trans _ _ (mkst R1 (Z_to_bv 64 AddrP.f_memcpy) M s6p_rom)); [exact Hms1|].
      apply (msteps_trans _ _ (mkst R2 (Z_to_bv 64 (addr! (AddrP.f_inflate + 0x10f4))) M2 s6p_rom)); [exact Hms2 | exact Hms3]. }
    split; [exact HE3|]. split; [rewrite zw_mod; exact G12'|]. split; [apply Z.mod_pos_bound; lia|].
    split; [apply exh_land512_sz|]. split; [exact HM2|]. split; [exact HRC2|].
    split.
    { subst M2 dst. apply exh_hrep6_memcpy; [exact HR | exact Ex | lia | rewrite Hlb, Hn; unfold zlength in *; lia | exact S1
                                            | rewrite Ex; exact P1 | rewrite Ex; exact P2]. }
    split; [exact (exh_hctx6_ext v hb g l _ Ex Ezl HC)|].
    split.
    { intros x Hx. apply Hag. intros Hin. apply Hx. cbn in Hin. apply Hin_fp. lia. }
    split; [exact Hg|].
    intros x Hx. exact (exh_hfp6_ext _ hb g l _ x Ex Ezl Hx).
  Qed.
End ExtTo.
End FXG.
