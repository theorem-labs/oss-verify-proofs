(*        2026-11-12 (minigzip at zlib 1.4): NEW text.  gz_decomp's G contract with [out] as the destination
   (user = false, gz_fetch's call), on GzR/PDecompGS's run core.  The inflate call and the tail are        's
   1.3.1 walks (GzR/PDecompG.v md5 c23a472868ec72a09d3c526e6c56d210: pfd_infl's first half, pfd_tail + pfd_ret),
   carried to 1.4's code (RDecomp14's segments: frame 96, one exit through the tail) and to the core's shapes. *)
(** MgU copy at zlib 1.4 (      , 2026-11-12): the plain 1.4 text of union u6 (below) over [usegs], minigzip's
    UBSan image MU, with the MgU copies of its GzR imports and MU's pcs. *)

(** * GzR.PDecompGO — gz_decomp's contract on a GZP of any content, [out] as the destination (zlib 1.4)

    The destination of [PDecompGS]'s core: no client footprint, next_out = [out] + s_nout, and the window's
    bookkeeping ([out]'s block and length as at entry, next_out + avail_out constant).
    - [pfo_tail]: the tail from 0x1f064: x.have, x.next, junk / how after Z_STREAM_END, the frame popped, 0 or -1;
      the handle is [PDecompGM.gdtail false] of the loop's last handle, in relation again;
    - [pfo_infl]: one inflate call into [out]'s window ([GzReadCallsG.inflate_specN] at X = []);
    - [gz_decomp_ok14_false]: [PDecompGS.decomp_body14 false]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image ITree
  ITreeLeaf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls
  GzContractsRs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadContracts GzReadCalls GzRFrame RLook PAvail
  GzReadContractsG GzReadContractsGN GzReadCallsG RAvail RAvailG PAvailG PFetchGM PFetchGR RDecompG PDecompGM PDecompGS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzComp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzCompU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section DecompO.
Context {St ptr DS IS Cl : Type} {X : @DCtx St ptr DS IS Cl}.
Local Notation G := (gzst ptr DS IS).

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).
Local Notation rliveG := (rd_liveG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).
Local Notation rafterG := (rd_afterG usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_file).

Section RunO.
Variables (g0 : G) (c : Cl) (s0 : St) (m0 : mem) (sp tp gp ra : word) (lo : Z).
Variables (s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 : word).
Hypothesis Henv0 : env c s0 m0 (own (Some g0)) sp tp lo.
Hypothesis Hlo : lo <= bv_unsigned sp - stack_of FGz_decomp.
Hypothesis Hsp16 : bv_unsigned sp mod 16 = 0.
Hypothesis Hhad0 : 0 < s_aout (g_strm g0) < 2 ^ 31.
(** The window: [out]'s block, next_out at entry [po + nout0], avail_out at entry [had]. *)
Variable po : ptr.
Hypothesis Epo0 : b_ptr (g_out g0) = Some po.
Hypothesis Hwin0 : 0 <= s_nout (g_strm g0) /\ s_nout (g_strm g0) + s_aout (g_strm g0) <= zlen (b_data (g_out g0)).

Local Notation usp := (bv_unsigned sp).
Local Notation A := (addr (g_self g0)).
Local Notation had := (s_aout (g_strm g0)).
Local Notation DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 :=
  (mkR ra' (wz (usp + -96)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 (wz (A + 136)) (wz had) (wz (-1))
       (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6).

(** The destination: next_out is [out] + s_nout; [out] is the same block, as long as at entry; the window's end
    stays where it was. *)
Definition NOo (g : G) (acc : list Z) : Z := addr po + s_nout (g_strm g).

Definition Do (g : G) (acc : list Z) (m : mem) : Prop :=
  b_ptr (g_out g) = Some po /\ zlen (b_data (g_out g)) = zlen (b_data (g_out g0))
  /\ s_nout (g_strm g) + s_aout (g_strm g) = s_nout (g_strm g0) + had.

(** gz_decomp's post at user = false ([PDecompGS.decomp_spec14]'s, its user = true clauses left out). *)
Definition Qo : G * list Z * Z -> St -> machine_state -> Prop :=
  gz_post usegs env frame ra sp gp tp s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 c s0 m0 lo [] []
    (fun r => own (Some (fst (fst r))))
    (fun r s' m' a0' =>
       a0' = gzw (snd r) /\ (snd r = 0 \/ snd r = -1) /\ g_mode (fst (fst r)) = GZ_READ
       /\ rafterG A (Some (fst (fst r))) s' m' /\ same_posG g0 (fst (fst r))
       /\ (snd r = 0 -> g_size (fst (fst r)) <> 0)).

Local Notation dinvO := (dinv g0 c s0 m0 sp tp ra lo s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r [] NOo Do).
Local Notation tinvO := (tinv g0 c s0 m0 sp tp ra lo s0r s1r s2r s3r s4r s5r s6r s7r s8r s9r [] NOo Do).

Lemma pfo_NO_same : forall g g' acc, dst_same g g' -> NOo g' acc = NOo g acc.
Proof. intros g g' acc (_ & E & _). unfold NOo. rewrite E. reflexivity. Qed.

Lemma pfo_D_same : forall g g' acc (m m' : mem), Do g acc m -> dst_same g g' -> Do g' acc m'.
Proof.
  intros g g' acc m m' (H1 & H2 & H3) (E1 & E2 & E3). unfold Do. rewrite E1, E2, E3.
  split; [exact H1| split; [exact H2| exact H3]].
Qed.

(** The tail from 0x1f064 with the loop's last handle [g] and s1 = [r]: x.have = what was produced, x.next = where it
    starts in [out], junk = 0 and how = LOOK after Z_STREAM_END; the frame popped; 0, or -1 when [r] is neither Z_OK
    nor Z_STREAM_END. *)
Lemma pfo_tail : forall (g : G) (r : Z) acc s m (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  dinvO g acc s m -> (g_how g = GZIP \/ g_how g = LOOK) -> - 2 ^ 31 <= r < 2 ^ 31 ->
  (r = 1 \/ g_how g = LOOK -> g_err g <> Z_BUF_ERROR) -> frm0 fc ->
  evt usegs (Qo (gdtail false had g r, acc, gdres r) s)
    (MS (DR ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz r) t3 t4 t5 t6) F (wz PC_GDC_TAIL) fc None m (seg_rom usegs)).
Proof.
  laws. intros g r acc s m ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc
    (INV & DO & Hao & (Epo & Elen & Hno)) Hhow Hr Hbuf Hfc.
  unfold NOo in DO.
  pose proof INV as (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz).
  pose proof (pfd_env0 g0 c s0 m0 sp tp lo Henv0 Hlo) as (Hlo0 & Hsp63 & HAlo & Hlo96).
  pose proof (pfd_spi g0 c s0 m0 sp tp lo Henv0 Hlo) as Hspi. pose proof Hhad0 as Hhad. pose proof Hwin0 as Hwin.
  destruct (pfd_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  pose proof (Her g eq_refl) as Her0.
  pose proof Hfields as (_ & Hfo & _).
  destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp). rewrite Epo in Epo'. injection Epo' as <-.
  assert (Hout_o : In (outp, outp + zlen (b_data (g_out g))) (gz_fp addr dblocks iblocks g)).
  { apply in_gzfp_owned. rewrite Eoutp. apply (in_fp addr _ (po, zlen (b_data (g_out g)))).
    apply in_owned_out; [exact Hsz| exact Epo]. }
  pose proof (proj1 (Forall_forall _ _) Hrng _ Hout_o) as Horng. cbn [fst snd] in Horng. rewrite Eoutp in Horng.
  assert (HK : in_int (g_how g) /\ 0 <= s_nout (g_strm g) /\ s_nout (g_strm g) <= 2 * g_size g
               /\ zlen (b_data (g_out g)) = 2 * g_size g).
  { pose proof Hgok as K. unfold gz_ok in K. hsp K.
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    match goal with K1 : out_live g -> _ |- _ => pose proof (K1 (conj Hsz (or_introl Hm))) as Hol2 end.
    rewrite Hm, Z.eqb_refl in Hol2. exact Hol2. }
  destruct HK as (Hinthow & Hn0 & Hn2 & Hol2).
  pose proof (pfd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs DO) as ZP.
  pose proof (glk_hd_of g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hm Hhead) as GH.
  assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
  eapply evt_mono.
  { eapply gdc_tail with (A := A) (lo := lo) (had := had) (r := r) (j := j);
      first [exact FR | exact STK | exact GH | exact ZP | exact MI | lia]. }
  intros ms' (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m' & -> & GH' & ZP' & MU & WM & MI'
              & STK').
  rewrite gdtail_T.
  change (if false then x_next (g_x g) else s_nout (g_strm g) - (had - s_aout (g_strm g)))
    with (s_nout (g_strm g) - (had - s_aout (g_strm g))).
  set (hw := if r =? 1 then LOOK else g_how g) in *. set (jk := if r =? 1 then 0 else g_junk g) in *.
  set (hv := had - s_aout (g_strm g)) in *.
  set (xn := s_nout (g_strm g) - hv) in *.
  assert (MU2 : munch [(A, A + GZ_OFF_STRM + ZSTREAM_PUB)] m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    unfold GZ_OFF_STRM, ZSTREAM_PUB in *. split; [lia| exact I]. }
  assert (Hhv : 0 <= hv < 2 ^ 31) by (unfold hv; lia).
  assert (Hxn : 0 <= xn <= 2 * g_size g) by (unfold xn, hv; lia).
  assert (Hok' : gz_ok (gdT hw jk xn hv g)).
  { apply pfd_ok_T; [exact Hgok| unfold hw; destruct (r =? 1); [exact pfd_in_int_LOOK| exact Hinthow]| exact Hhv
                    | exact Hxn]. }
  assert (Hgz' : gzh s m' A (Some (gdT hw jk xn hv g))).
  { eapply (pfd_gzh_T g hw jk xn hv s m m' A nxt inp outp start skip ni no ti to past rst ao pad0 pad1 p1 p2
              (addr po + s_nout (g_strm g) - hv) (addr po + s_nout (g_strm g)) (s_aout (g_strm g)));
      first [exact EA | exact HA0 | exact HA63 | exact Hfields | exact Hmem | exact Hz | exact Hdisj | exact Hrng
            | exact Hm | exact Hsz | exact Her0 | exact L16 | exact MU2 | exact WM | exact GH' | exact ZP'
            | exact Hok' | idtac].
    intros _. rewrite Eoutp. unfold xn. lia. }
  assert (Her' : er_rd (gdT hw jk xn hv g)).
  { apply pfd_er_T; [exact Her0| exact Hm| | | |].
    - unfold hw. destruct (r =? 1); [right| left]; reflexivity.
    - unfold hw. destruct (Z.eqb_spec r 1) as [E1|N1]; intros E; apply Hbuf; [left; exact E1| right; exact E].
    - unfold jk. destruct (r =? 1); [right| left]; reflexivity.
    - intros _. unfold xn, hv. lia. }
  (* env: the head writes are the handle's own, then the frame pops *)
  assert (MUo : munch ((lo, bv_unsigned (wz (usp + -96))) :: fp_of addr (own (Some g))) m m').
  { eapply munch_weaken; [|exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [_ Hx].
    split; [|exact I]. change (fp_of addr (own (Some g))) with (gz_fp addr dblocks iblocks g) in Hx.
    pose proof (outside_in _ _ _ _ Hx (in_gzfp_self addr dblocks iblocks g)) as Hn. rewrite <- EA in Hn.
    unfold GZ_STATE_SIZE in Hn. unfold GZ_OFF_STRM. lia. }
  destruct (Lown c s m m' _ _ tp lo Henv MUo WM MI') as [Henv' Hfr'].
  assert (STKt : stk usegs m' (bv_unsigned (wz (usp + -96))) usp).
  { rewrite Hspi. eapply pa_stk_sub; [exact STK'| lia]. }
  pose proof (Lpop c s m' _ sp (wz (usp + -96)) tp lo s0 m0 _ Henv' Henv0 ltac:(rewrite Hspi; lia) STKt) as Henv4.
  pose proof (Lmono c s s m m' sp (wz (usp + -96)) [] [] Hfr' ltac:(rewrite Hspi; lia) (fun x H => H)) as Fr2.
  unfold Qo, gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
  split; [cbv beta; cbn [fst]; exact Henv4|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr Fr2)|].
  split; [apply keeps_nil|].
  cbn [fst snd].
  split; [rewrite pa_gzw_wz; reflexivity|].
  split; [unfold gdres; destruct (r =? Z_STREAM_END); [left; reflexivity| destruct (r =? Z_OK); [left| right];
                                                                           reflexivity]|].
  split; [exact Hm|].
  split.
  { split; [exact Hgz'|]. split; [intros g1 E; injection E as <-; exact Her'|].
    intros g1 E _. injection E as <-. exact (Hrok g eq_refl Hm). }
  split; [exact (pfd_same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]]))|].
  intros _. exact Hsz.
Qed.

(** One inflate call of a round: inflate(strm, Z_NO_FLUSH) into [out]'s window; the round's handle is in relation
    again, at the loop invariant. *)
Lemma pfo_infl : forall (g : G) acc is s m (t0 t1 t2 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  tinvO g acc s m -> 0 < s_aout (g_strm g) -> s_ain (g_strm g) <> 0 -> s_z (g_strm g) = ZInf is -> frm0 fc ->
  implM usegs (gi_inflate gops is (in_avail g) (s_aout (g_strm g))) s
    (fun res s' ms' =>
       let '(is', used, outb, rc, zmsg) := res in
       exists (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
         ms' = MS (DR (wz PC_GDC_INFL_RET) u0 u1 u2 (wz rc) u3 u4 u5 u6 u7 u8 u9 s1v u10 u11 u12 u13) F'
                  (wz PC_GDC_INFL_RET) fc' None m' (seg_rom usegs)
         /\ frm0 fc' /\ tinvO (gd_g3 false g is' used outb) (gd_acc false acc outb) s' m'
         /\ - 2 ^ 31 <= rc < 2 ^ 31 /\ gd_mfact (A + GZ_OFF_STRM + ZSTREAM_PUB) zmsg m')
    (MS (DR (wz PC_GDC_INFL_RET) t0 t1 t2 (wz (A + 136)) (wz 0) a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6) F (wz GDC_INFLATE) fc
        None m (seg_rom usegs)).
Proof.
  laws. intros g acc is s m t0 t1 t2 a2 a3 a4 a5 a6 a7 s1v t3 t4 t5 t6 F fc
    ((INV & DO & Hao & (Epo & Elen & Hno)) & Ehow) Hao0 Hain Ez Hfc.
  unfold NOo in DO.
  pose proof INV as (Henv & Hfr & [j FR] & STK & Hgz & Hm & Her & Hrok & Hpos & MI & Hsz).
  pose proof (pfd_env0 g0 c s0 m0 sp tp lo Henv0 Hlo) as (Hlo0 & Hsp63 & HAlo & Hlo96).
  pose proof (pfd_spi g0 c s0 m0 sp tp lo Henv0 Hlo) as Hspi.
  pose proof (pfd_sp96_mod g0 c s0 m0 sp tp lo Henv0 Hlo Hsp16) as Hsp96.
  pose proof (pfd_stk sp lo Hlo) as (_ & Hstki & _).
  pose proof Hhad0 as Hhad. pose proof Hwin0 as Hwin.
  destruct (pfd_rel_rd s m A g Hgz Hm) as (nxt & inp & outp & start & skip & ni & no & ti & to & past & rst & ao & pad0 &
    pad1 & p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng & EA & Hgok & HA0 & HA63).
  pose proof (Her g eq_refl) as Her0.
  destruct (Her0 Hm) as (_ & _ & _ & _ & _ & _ & E7 & _ & E9 & E10 & _ & _ & _ & _ & _ & Hout & _).
  destruct (E7 Hain) as (off & Esrc & Hoff0 & Hoff1).
  pose proof Hfields as (Hfi & Hfo & _ & _ & _ & _ & Hfni & _).
  destruct (Hfi Hsz) as (pi & Epi & Einp).
  destruct (Hfo (conj Hsz (or_introl Hm))) as (po' & Epo' & Eoutp). rewrite Epo in Epo'. injection Epo' as <-.
  subst inp outp.
  pose proof (Hfni Hain) as Eni. rewrite Esrc in Eni. cbv iota in Eni.
  assert (HK : 0 <= g_size g < 2 ^ 31 /\ 0 <= s_nout (g_strm g) /\ s_nout (g_strm g) <= 2 * g_size g
               /\ 0 <= s_ain (g_strm g)
               /\ zlen (b_data (g_in g)) = g_size g /\ zlen (b_data (g_out g)) = 2 * g_size g).
  { pose proof Hgok as K. unfold gz_ok in K. hsp K.
    split; [split; assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    match goal with K1 : g_size g <> 0 -> _, K2 : out_live g -> _ |- _ =>
      pose proof (K1 Hsz) as Hinl; pose proof (K2 (conj Hsz (or_introl Hm))) as Hol2 end.
    rewrite Hm, Z.eqb_refl in Hinl, Hol2. split; [rewrite Hinl; lia| exact Hol2]. }
  destruct HK as (Hsz31 & Hn0 & Hn2 & Hain0 & Hinl & Hol2).
  unfold gz_zstate in Hz. rewrite Ez in Hz. destruct Hz as (Hzri & Eti & Eto). subst ti to.
  assert (Linb : zlen (in_avail g) = s_ain (g_strm g)).
  { unfold in_avail. rewrite Esrc. unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. }
  assert (Hna : s_nout (g_strm g) + s_aout (g_strm g) <= zlen (b_data (g_out g))) by lia.
  assert (Lw : zlen (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) = s_aout (g_strm g)).
  { unfold lsub, zlen in *. rewrite length_firstn, length_skipn. lia. }
  destruct (pfd_infl_sep g is pi po off (wz (usp + -96)) Hsz Epi Epo Ez Hdisj Hoff0 ltac:(lia) ltac:(lia) ltac:(lia) Hna)
    as (Sio & Swo & Skx & Sso & Sws & Sio2 & Skxo).
  rewrite <- EA in Skx, Sso, Sws.
  pose proof (pfd_own_inf g is Hsz Ez) as Eown.
  pose proof (pfd_zs_fix _ _ _ _ _ _ _ _ _ _ _ _ Hzs DO) as ZP.
  rewrite <- Linb, <- Lw in ZP.
  (* inflate(strm, Z_NO_FLUSH) *)
  rewrite <- Lw.
  pose proof (pfd_in_sep g is pi po off Hsz Epi Epo Ez Hdisj Hoff0 ltac:(lia)) as Sin.
  rewrite <- EA in Sin.
  assert (Hain4 : s_ain (g_strm g) + 4 < 2 ^ 31).
  { destruct E9 as [E|E]; [contradiction| clear - E E10 Hoff0 Hoff1; lia]. }
  pose proof (INFLN (oinf g) [] (ikeep g (addr pi) (addr po)) (A + GZ_OFF_STRM) ni (addr po + s_nout (g_strm g)) is
                (in_avail g) (lsub (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) p1 p2
                ltac:(rewrite Lw; lia) ltac:(rewrite Linb; lia) ltac:(rewrite Linb, Lw; lia)
                ltac:(intros C; exfalso; apply C; reflexivity)
                ltac:(left; split; [reflexivity| rewrite Lw; exact Swo]) ltac:(rewrite Lw; exact Skx) Sso
                ltac:(rewrite Lw; exact Sws)) as IC.
  clear Hain4.
  unfold call_contract in IC.
  eapply implM_mono.
  { eapply IC; [rewrite <- Eown; exact Henv| | rewrite Hspi; lia| exact Hsp96| exact Hfc].
    cbv beta. split; [exact ZP|]. split; [exact Hzri|]. split.
    { pose proof Hmem as (Hin & _). specialize (Hin Hsz). unfold in_avail. rewrite Esrc, Eni.
      apply (GzCompU.bytes_at_lsub m (addr pi) (b_data (g_in g)) off (s_ain (g_strm g)) (proj1 Hin)); lia. }
    split.
    { pose proof Hmem as (_ & Hou & _). specialize (Hou (conj Hsz (or_introl Hm))).
      rewrite (pfd_split3 (b_data (g_out g)) (s_nout (g_strm g)) (s_aout (g_strm g))) in Hou by lia.
      apply pfd_u8arr_split3 in Hou. destruct Hou as (_ & Hw & _).
      assert (Lf : zlen (firstn (Z.to_nat (s_nout (g_strm g))) (b_data (g_out g))) = s_nout (g_strm g))
        by (unfold zlen in *; rewrite length_firstn; lia).
      rewrite Lf in Hw. exact Hw. }
    split; [reflexivity|]. split; [rewrite pa_gzw_wz; reflexivity|].
    split; [rewrite Linb, Eni; exact Sio2|]. split; [rewrite Linb, Eni; exact Sin|].
    split; [exact Skxo| left; reflexivity]. }
  clear Sin.
  intros [[[[is' used] outb] rc] zmsg] s' ms' Hp. unfold gz_post in Hp.
  destruct Hp as (k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & k8 & k9 & k10 & k11 & k12 & k13 & k14 & F' & fc' & m' & -> &
                  Hfc' & Henv2 & Hfr2 & Hk2 & HR).
  cbv beta iota in HR.
  destruct HR as (Ea0 & Hrc & _ & Hused & Hob & (p1' & p2' & ZP2) & U2 & Hob8 & Hzri2 & (nb & Enb & Dnb & Rnb & Xnb)
                  & Hmsg2).
  rewrite pa_gzw_wz in Ea0. subst k3.
  rewrite ret_pc_even by (unfold PC_GDC_INFL_RET; lia).
  pose proof (Lmi _ _ _ _ _ _ _ Henv2) as MI2.
  rewrite Linb in Hused, ZP2. rewrite Lw in Hob, ZP2.
  unfold in_int in Hrc.
  assert (Hob0 : 0 <= zlen outb) by (unfold zlen; lia).
  exists k0, k1, k2, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, F', fc', m'.
  split; [reflexivity|]. split; [exact Hfc'|].
  split; [| split; [exact Hrc| exact Hmsg2]].
  (* the round's handle *)
  change (gd_g3 false g is' used outb) with (out_put outb (in_advance used (set_z (ZInf is') g))).
  change (gd_acc false acc outb) with acc.
  assert (Eown3 : own (Some (out_put outb (in_advance used (set_z (ZInf is') g)))) = oinf g ++ iblocks is').
  { change (own (Some (out_put outb (in_advance used (set_z (ZInf is') g)))))
      with (gz_allocs dblocks iblocks (out_put outb (in_advance used (set_z (ZInf is') g)))).
    rewrite (pfd_allocs_infl g is is' used outb nb Ez Enb ltac:(apply GzComp.lput_len; lia)).
    change (gz_allocs dblocks iblocks g) with (own (Some g)). rewrite Eown, Enb, app_assoc. reflexivity. }
  assert (Hgz3 : gzh s' m' A (Some (out_put outb (in_advance used (set_z (ZInf is') g))))).
  { split.
    - split; [exact EA|]. rewrite EA in ZP2, Hzri2, Hhead |- *.
      eapply (pfd_rel_infl m m' g is is' used outb nb pi po off);
        first [exact Hm | exact Hsz | exact Epi | exact Epo | exact Ez | exact Hain | exact Esrc | exact Hhead
               | exact Hfields | exact Hmem | exact Hdisj | exact Hrng | exact Hk2 | exact Enb | exact Dnb | exact Rnb
               | exact ZP2 | exact Hzri2 | exact U2 | lia | idtac].
      rewrite <- Eown in Xnb. exact Xnb.
    - intros g1 E. injection E as <-. split; [| split; assumption].
      apply pfd_ok_infl; [exact Hgok| lia| lia| lia| lia| lia]. }
  split; [| exact Ehow].
  split; [| split; [| split]].
  - split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]].
    + rewrite Eown3. exact Henv2.
    + eapply Ltrans; [exact Hfr| eapply Lmono; [exact Hfr2| rewrite Hspi; lia| intros x _; exact I]].
    + exists j. apply (pa_rw_cells_eq usegs m m' _ _ FR). intros x Hx.
      eapply Labove; [exact Hfr2| rewrite Hspi; lia| exact I].
    + pose proof (Lstk _ _ _ _ _ _ _ Henv2) as S2. rewrite Hspi in S2. exact S2.
    + exact Hgz3.
    + exact Hm.
    + intros g1 E. injection E as <-.
      apply (pfd_er_infl g is' used outb off); [exact Her0| exact Hm| exact Hain| exact Esrc| lia| exact Hob8].
    + intros g1 E _. injection E as <-. exact (rd_frame _ _ _ _ _ _ _ _ Hfr2 (Hrok g eq_refl Hm)).
    + exact (pfd_same_posG_trans _ _ _ Hpos ltac:(split; [reflexivity| split; [reflexivity| split; reflexivity]])).
    + exact MI2.
    + exact Hsz.
  - unfold NOo.
    cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_nout s_aout].
    pose proof (pfd_zs_out _ _ _ _ _ _ _ _ _ _ ZP2) as D2.
    replace (addr po + (s_nout (g_strm g) + zlen outb)) with (addr po + s_nout (g_strm g) + zlen outb) by lia.
    exact D2.
  - cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_aout].
    unfold zlen in *. lia.
  - unfold Do. split; [exact Epo|]. split.
    + cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_out b_data g_strm
           s_nout].
      rewrite GzComp.lput_len by lia. exact Elen.
    + cbn [out_put in_advance set_z set_aout set_nout set_outb set_out set_ain set_src set_strm g_strm s_nout s_aout].
      lia.
Qed.

(** gz_decomp from its entry, user = false. *)
Lemma pfo_decomp : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzh s0 m0 A (Some g0) -> g_mode g0 = GZ_READ -> gz_erG (Some g0) -> rd_okG rd_file (Some g0) s0 ->
  rw_cells usegs m0 (A + GZ_OFF_STRM + 24) [C8 (wz (NOo g0 [])); C4 (wz had)] ->
  g_how g0 = GZIP -> frm0 fc ->
  implM usegs (gz_decomp gops gfuel g0 false) s0 Qo
    (MS (mkR ra sp gp tp t0 t1 t2 s0r s1r (wz A) a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r s5r s6r s7r s8r s9r s10 s11 t3 t4 t5
             t6) F (wz GDC_DECOMP) fc None m0 (seg_rom usegs)).
Proof.
  intros t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc Hgz Hm Her Hrok DO Ehow Hfc.
  eapply pfd_decomp with (user := false) (Xf := []) (NO := NOo) (D := Do) (Qd := Qo);
    first [exact Henv0 | exact Hlo | exact Hsp16 | exact Hhad0 | exact pfo_NO_same | exact pfo_tail | exact pfo_infl
          | exact Hgz | exact Hm | exact Her | exact Hrok | exact DO | exact Ehow | exact Hfc | idtac].
  - intros g g' acc m m' H _ _ E. exact (pfo_D_same g g' acc m m' H E).
  - intros g g' acc s s' m m' H _ _ E. exact (pfo_D_same g g' acc m m' H E).
  - split; [exact Epo0| split; reflexivity].
Qed.

End RunO.

(** gz_decomp's contract at user = false (gz_fetch's call), on the plain image, zlib 1.4. *)
Theorem gz_decomp_ok14_false : decomp_body14 false.
Proof.
  unfold decomp_body14, gz_decomp_half14, gz_decomp_spec14, gz_contract, call_contract.
  intros g file Bo Ehow Haout _.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
    Henv (Hlive & DO & Hout & _) Hlo Hsp Hfc.
  destruct (Hout eq_refl) as (p & Ep & EBo & Hn0 & Hn2).
  destruct Hlive as ((Hgz & Ea0) & Hm & Her & Hrok). subst a0.
  pose proof Hgz as ((Efile & _) & Hok). subst file.
  destruct (Hok g eq_refl) as (Hgok & _ & _).
  pose proof (pfd_er_gzip_size g (Her g eq_refl) Hm Ehow) as Hsz.
  assert (Hol2 : zlen (b_data (g_out g)) = 2 * g_size g).
  { pose proof Hgok as K. unfold gz_ok in K. hsp K.
    match goal with K2 : out_live g -> _ |- _ => pose proof (K2 (conj Hsz (or_introl Hm))) as Hol2 end.
    rewrite Hm, Z.eqb_refl in Hol2. exact Hol2. }
  change (wz (gzio_pc_u FGz_decomp)) with (wz GDC_DECOMP).
  eapply implM_mono.
  { eapply (pfo_decomp g c s m sp tp gp ra lo s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Henv Hlo Hsp Haout p Ep);
      first [exact Hgz | exact Hm | exact Her | exact Hrok | exact Ehow | exact Hfc | lia | idtac].
    unfold NOo. rewrite <- EBo. exact DO. }
  intros r s' ms' Hq. unfold Qo, gz_post in Hq |- *.
  destruct Hq as (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & F' & fc' & m' & Hms &
                  Hfc' & Henv' & Hfr' & Hk' & (R1 & R2 & R3 & R4 & R5 & R6)).
  exists w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, F', fc', m'.
  split; [exact Hms|]. split; [exact Hfc'|]. split; [exact Henv'|]. split; [exact Hfr'|]. split; [exact Hk'|].
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [intros _; exact R4|].
  split; [intros C; discriminate C|]. split; [exact R5|].
  split; [intros C; discriminate C|]. split; [exact R6| intros C; discriminate C].
Qed.

End DecompO.
