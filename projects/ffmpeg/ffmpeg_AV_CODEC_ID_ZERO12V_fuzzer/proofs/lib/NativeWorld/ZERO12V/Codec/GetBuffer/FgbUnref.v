(* SPDX-License-Identifier: MIT *)
(** av_frame_unref(frame) on a frame at get_frame_defaults ([FfgbSpec.S_frame_unref_nobuf] with the precondition
    [fu_pre]: [frame_dflt] and the frame apart from errno), stack bound 256: every reference field is NULL, so
    av_frame_side_data_free, av_buffer_unref (ten times), av_freep, av_free / free(NULL), av_dict_free,
    av_refstruct_unref and av_channel_layout_uninit return at once; they are run by the engine with the caller
    (their code is in the table, one leaf).  The memset of get_frame_defaults is a call by the closed contract
    [Gb2SpecN.S_memset0n] ([FnInv.FI_call]: the frame region dropped and re-entered as 424 zero bytes); the stores of
    get_frame_defaults and the return are a second engine segment.  The frame's final chunks give [frame_dflt] by
    computation ([dflt_of_chunks]). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtBFrame EngBase ZdenBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv FnRet CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbArith Gb2Spec Gb2Eng Gb2SpecN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import ImgRo.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FfgbSpec ZdenW.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import FgbE FgbEinval GbDflt MsetN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FfgbSites.
Import ListNotations.
Open Scope Z_scope.

(* ---------- a code table made of several functions ---------- *)
Fixpoint build_tables (l : list (Z * nat)) : ctable :=
  match l with [] => TEmpty | (a, n) :: l' => build_table Plain.M.loaded_segments a n (build_tables l') end.
Definition table_keys (l : list (Z * nat)) : list Z := flat_map (fun an => map (fun k => fst an + 4 * Z.of_nat k) (seq 0 (snd an))) l.
Lemma tables_keys : forall l q w, Forall (fun p => 0 <= fst p) l -> clookup (build_tables l) q = Some w -> In q (table_keys l).
Proof.
induction l as [|[a n] l IH]; intros q w Hpos H.
- cbn in H. unfold clookup in H. destruct (0 <=? q); [destruct (ckey q); cbn in H; discriminate | discriminate].
- cbn [build_tables] in H. inversion Hpos as [|? ? Ha Hl]; subst. cbn [fst] in Ha.
  destruct (build_table_keys Plain.M.loaded_segments n a _ q w Ha H) as [H1|(k & Hk & ->)].
  + cbn [table_keys flat_map]. apply in_or_app. right. exact (IH q w Hl H1).
  + cbn [table_keys flat_map]. apply in_or_app. left. apply in_map_iff. exists k. split; [reflexivity | apply in_seq; cbn [snd]; lia].
Qed.

Definition FU0 : Z := FFGB_FRAME_UNREF.
Definition fu_fns : list (Z * nat) :=
  [(FU0, 76%nat); (FU_SIDE_DATA_FREE, 38%nat); (FU_BUFFER_UNREF, 32%nat); (FU_FREEP, 33%nat); (FU_AV_FREE, 2%nat);
   (FU_FREE, 1%nat); (FU_LIBC_FREE, 115%nat); (FU_DICT_FREE, 30%nat); (FU_RS_UNREF, 57%nat); (FU_CHL_UNINIT, 16%nat)].
Definition futbl : ctable := Eval vm_compute in build_tables fu_fns.
Definition fu_rl : list sv := map (fun i => match i with 0 => SLit 0 | _ => SOff i 0 end)%nat (seq 0 32).
Definition fstk : YP09.region := YP09.mkRegion (Some 2%nat) (-256) 0 (-256) 0 [].
Definition fu_chunks : list chunk := Eval cbv in (fdef_chunks ++ [mkChunk 96 (CVal 8 (SOff 10 0))]).
Definition ffr : YP09.region := YP09.mkRegion (Some 10%nat) 0 424 0 424 fu_chunks.
Definition fu_facts : facts := mkFacts [(10%nat, mkAF 4096 (2 ^ 47) 0)] [] [].
Definition fu_inv : bx := BX (SX (mkSST FU0 fu_rl frs [fstk; ffr] None fu_facts) (XS [] [])) [] [] [] 210.
Definition u0s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments futbl 3000 [MEMSET] 8 fu_inv with Some l => l | None => [] end.
Definition U0 : bx := nth 0 u0s fu_inv.
Definition FU_RA : Z := FU_RA_MEMSET.
Definition csm : list (list (Z * Z) * list chunk) := [([], []); ([(0, 424)], [mkChunk 0 (CZero 424)])].
Definition U1 : bx := post_bx U0 FU_RA 264 csm [] [].
Definition u2s : list bx := Eval vm_compute in match exploreB Plain.M.loaded_segments futbl 3000 [FU_RET] 8 U1 with Some l => l | None => [] end.
Definition U2 : bx := nth 0 u2s U1.
Definition SKF : list sk_t := [(Some 2%nat, -256, 0, -256, 0); (Some 10%nat, 0, 424, 0, 424)].
Definition fin_chunks : list chunk := r_chunks (nth 1 (ss_mem (bss U2)) ffr).
(* every byte of get_frame_defaults' chunks is given by a literal chunk of the final frame region *)
Definition fin_ok : bool :=
  forallb (fun ch => forallb (fun k => let i := c_off ch + Z.of_nat k in
      match find (fun ch' => covers ch' i) fin_chunks with
      | Some ch' => lit_chunk ch' && Z.eqb (lit_val ch' (i - c_off ch')) (lit_val ch (Z.of_nat k))
      | None => false end) (seq 0 (Z.to_nat (c_len ch)))) fdef_chunks.
Lemma fin_ok_true : fin_ok = true. Proof. vm_compute. reflexivity. Qed.
Lemma fin_96 : In (mkChunk 96 (CVal 8 (SOff 10 0))) fin_chunks. Proof. vm_compute. tauto. Qed.
Definition fkeep : list nat := [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Lemma futbl_in_z : forallb (fun q => match clookup futbl q, clookup ztbl q with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end) (table_keys fu_fns) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma futbl_ok_z : table_ok zsegs futbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
assert (Hq : In q (table_keys fu_fns)).
{ apply (tables_keys fu_fns q w); [unfold fu_fns, FU0, FFGB_FRAME_UNREF, FU_SIDE_DATA_FREE, FU_BUFFER_UNREF, FU_FREEP, FU_AV_FREE, FU_FREE, FU_LIBC_FREE,
    FU_DICT_FREE, FU_RS_UNREF, FU_CHL_UNINIT; repeat (apply Forall_cons; [cbn [fst]; lia|]); apply Forall_nil|]. change (build_tables fu_fns) with futbl. exact H. }
pose proof futbl_in_z as C. rewrite forallb_forall in C. specialize (C q Hq).
rewrite H in C. destruct (clookup ztbl q) as [b|]; [|discriminate]. apply Z.eqb_eq in C. subst. reflexivity.
Qed.
Lemma u0_eq : exploreB zsegs futbl 3000 [MEMSET] 8 fu_inv = Some [U0]. Proof. vm_compute. reflexivity. Qed.
Lemma u2_eq : exploreB zsegs futbl 3000 [FU_RET] 8 U1 = Some [U2]. Proof. vm_compute. reflexivity. Qed.

Lemma lit_cbyte : forall E base ch i, lit_chunk ch = true -> 0 <= i < c_len ch ->
  cbyte zsegs E base (c_val ch) i = Some (Z_to_bv 8 (lit_val ch i)).
Proof.
intros E base [off cv] i Hl Hi. unfold lit_chunk in Hl. unfold lit_val. cbn [c_val] in *.
destruct cv as [n v| n | n | d s n]; try discriminate Hl.
- destruct v; try discriminate Hl. cbn [cbyte sv_denot]. rewrite Z_to_bv_bv_unsigned. reflexivity.
- cbn [cbyte]. reflexivity.
Qed.

(* the final frame region gives get_frame_defaults' bytes *)
Lemma dflt_of_chunks : forall E (m : word -> option byte) f h, h_mem h = m ->
  Forall (chunk_ok zsegs E m f) fin_chunks -> ew E 10 = Z_to_bv 64 f -> 0 <= f < 2 ^ 64 -> frame_dflt h f.
Proof.
intros E m f h Hm Hc E10 Hf. rewrite Forall_forall in Hc. split.
- intros E'. rewrite Forall_forall. intros ch Hch i Hi.
  destruct (fdef_lit ch Hch) as (Hl & O1 & O2).
  pose proof fin_ok_true as C. unfold fin_ok in C. rewrite forallb_forall in C. specialize (C ch Hch). rewrite forallb_forall in C.
  specialize (C (Z.to_nat i) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in C by lia.
  destruct (find (fun ch' => covers ch' (c_off ch + i)) fin_chunks) as [ch'|] eqn:Hfd; [|discriminate].
  apply andb_prop in C as [Hl' Heq]. apply Z.eqb_eq in Heq.
  destruct (find_some _ _ Hfd) as (Hin' & Hcv).
  exists (Z_to_bv 8 (lit_val ch i)). split; [exact (lit_cbyte E' (f + c_off ch) ch i Hl Hi)|].
  rewrite Hm. rewrite <- Z.add_assoc. rewrite (lit_byte E m f ch' (c_off ch + i) Hl' (Hc ch' Hin') Hcv), Heq. reflexivity.
- unfold h8. rewrite Hm. exact (chunk_fld8 E m f 96 (SOff 10 0) f Hf ltac:(rewrite denot_off0; exact E10) (Hc _ fin_96)).
Qed.

Section c. Context {rc : RunCeil}.
Definition fu_pre (h : hstate) (f : Z) : Prop :=
  frame_dflt h f /\ (f + 424 <= errno_addr B \/ errno_addr B + 4 <= f) /\ 4096 <= f /\ f + 424 <= alloc_ceiling /\
  st_init_done (h_A h) = true.
Lemma fu_pre_stable : low_stable fu_pre 424.
Proof.
intros h h' f (Hd & He & Hf0 & Hf1 & Hin) _ _ EA _ E. split; [|rewrite EA; tauto]. apply (dflt_move h h' f Hd).
intros i Hi. apply E; lia.
Qed.
Definition FU_STK : Z := 256.

Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis ERRNO_LOW : 0 <= errno_addr B /\ errno_addr B + 4 <= alloc_ceiling.
Local Notation SF := (S_frame_unref_nobuf FU_STK fu_pre).

Theorem frame_unref_holds : s_holds API SF FFGB_FRAME_UNREF.
Proof.
intros [fx L A regs mem md] f ((Hfrm & Harg & Hcp) & Hfp & Hpre).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_frame_unref_nobuf] in Hfrm, Harg, Hcp, Hfp, Hpre |- *.
destruct Hpre as ((Hdf & Herr0 & Hf4k & _ & Hinit) & Hf0 & Hf1 & Hfw). cbn [hs s_A h_A] in Hinit.
destruct Hdf as (Hdc & Hd96). cbn [h_mem] in Hdc. unfold h8 in Hd96. cbn [h_mem] in Hd96.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
pose proof YM05.alloc_ceiling_val as ACV.
unfold FU_STK in *.
set (sp := spZ regs) in *.
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
assert (G10 : getr regs (Z_to_bv 5 (10 + Z.of_nat 0)) = Z_to_bv 64 f) by exact (Harg 0%nat f eq_refl ltac:(lia)).
set (E0 := h_env regs fp_regs (fun _ => Z_to_bv 64 0)).
assert (W10 : ew E0 10 = Z_to_bv 64 f) by (unfold E0; rewrite h_ew_r by lia; exact G10).
assert (B10 : base_val E0 (Some 10%nat) = f) by (cbn [base_val]; rewrite W10; apply U64e; lia).
assert (B2 : base_val E0 (Some 2%nat) = sp) by (cbn [base_val]; unfold E0; rewrite h_ew_r by lia; reflexivity).
assert (RO : regs_ok E0 fu_rl regs).
{ intros r. destruct (reg_cases r) as (m & Hlt & ->).
  do 32 (destruct m as [|m]; [
    lazymatch goal with |- getr ?rr ?r = _ =>
      let v := eval vm_compute in (sr_get fu_rl r) in change (getr rr r = sv_denot E0 v) end;
    first [reflexivity | rewrite denot_off0; reflexivity] |]).
  lia. }
set (s0 := FS fx L A regs mem md).
set (W := fun a : Z => f <= a < f + 424).
assert (Wdec : forall a, W a \/ ~ W a) by (intros a; unfold W; lia).
assert (Wrange : forall a, scratch_k B 256 (s_regs s0) a \/ W a -> 0 <= a < 2 ^ 64)
  by (intros a [Ha|Ha]; [unfold scratch_k in Ha; change (s_regs s0) with regs in Ha; fold sp in Ha; destruct ERRNO_LOW; lia | unfold W in Ha; lia]).
set (Ex := fun (_ : layout) (_ : astate) (_ : Z) => False).
set (ms0 := @mkst fx regs (Z_to_bv 64 FU0) mem (seg_rom zsegs)).
assert (HFI0 : FI API s0 E0 210 256 W Ex L A md E0 fu_inv ms0).
{ split; [|split; [apply env_agree_refl|split; [exact HMR|split; [|split; [|split]]]]].
  - split; [split|].
    + unfold st_okF. cbn [fu_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
      rewrite frs_h. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact Hfrm|]. split; [reflexivity|]. split; [exact RO|]. split.
      * split; [reflexivity|]. split.
        -- constructor; [|constructor; [|constructor]]; unfold region_ok; cbn [fstk ffr r_base r_lo r_hi r_wlo r_whi r_chunks].
           ++ rewrite B2. split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
           ++ rewrite B10. split; [lia|]. split; [lia|]. split; [intros o Ho; replace (f + o) with (f + o) by lia; exact (proj1 (Hfw o Ho))|].
              change fu_chunks with (fdef_chunks ++ [mkChunk 96 (CVal 8 (SOff 10 0))]). apply Forall_app. split; [exact (Hdc E0)|].
              constructor; [|constructor]. apply (chunk8_ok E0 mem f 96 10 f); [lia | exact W10 | exact Hd96].
        -- cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint.
           cbn [fstk ffr r_base r_lo r_hi]. rewrite B2, B10. repeat split; lia.
      * split; [|split; exact I]. cbn [atoms_ok fu_facts f_atoms]. unfold afact_ok. cbn [af_lo af_hi af_al2].
        fold (u E0 10). unfold u. rewrite W10, U64e by lia. rewrite Z.mod_1_r. repeat split; lia.
    + split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
    + split; [constructor|]. split; constructor.
  - intros a _ _ _ _. cbn. split; [reflexivity | tauto].
  - intros x Hx. unfold scratch_k in Hx. change (s_regs s0) with regs in Hx. fold sp in Hx. destruct Hx as [Hx|Hx]; [apply Hstkw; exact Hx | apply Herr; exact Hx].
  - intros x Hx. unfold W in Hx. replace x with (f + (x - f)) by lia. exact (proj1 (Hfw (x - f) ltac:(lia))).
  - split; [exact Hfrm | intros r; reflexivity]. }
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh0 & Hlz & _).
change (SR zsegs (mkCfg ms0 md) (fc_out (to_fc API SF) s0 f)).
assert (SK0 : skB fu_inv = SKF) by (vm_compute; reflexivity).
assert (WINW : forall E (S : bx), (forall n, (n < 210)%nat -> ew E n = ew E0 n) -> skB S = SKF -> forall a, in_win E S a -> scratch_k B 256 (s_regs s0) a \/ W a).
{ intros E S EA SK a (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
  destruct Ht as [Hq|[Hq|[]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; rewrite EA in Ha by lia.
  - change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha. rewrite B2 in Ha.
    left. unfold scratch_k. change (s_regs s0) with regs. fold sp. left. lia.
  - change (bv_unsigned (ew E0 10)) with (base_val E0 (Some 10%nat)) in Ha. rewrite B10 in Ha. right. unfold W. lia. }
assert (WINO : forall E (S : bx), (forall n, (n < 210)%nat -> ew E n = ew E0 n) -> skB S = SKF -> forall a, in_win E S a -> in_user L A a \/ ~ owned B L A a).
{ intros E S EA SK a Ha. right. destruct (WINW E S EA SK a Ha) as [Hs|Hw]; intros Ho.
  - pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho). unfold scratch_k in Hs. change (s_regs s0) with regs in Hs. fold sp in Hs.
    destruct Hs as [Hs|Hs]; [lia|]. apply (Hfp a); [|right; exact Hs]. (* errno is never a window here *)
    destruct (WINW E S EA SK a Ha) as [_|Hw']; [|exact Hw']. exfalso. unfold in_win in Ha.
    destruct Ha as (b & lo & hi & wl & wh & Ht & Ha). rewrite SK in Ht.
    destruct Ht as [Hq|[Hq|[]]]; injection Hq as <- <- <- <- <-; cbn [base_val] in Ha; rewrite EA in Ha by lia.
    + change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)) in Ha. rewrite B2 in Ha. destruct ERRNO_LOW. lia.
    + change (bv_unsigned (ew E0 10)) with (base_val E0 (Some 10%nat)) in Ha. rewrite B10 in Ha. lia.
  - unfold W in Hw. exact (proj2 (Hfw (a - f) ltac:(lia)) ltac:(replace (f + (a - f)) with a by lia; exact Ho)). }
apply (FI_seg API AX futbl futbl_ok_z s0 E0 210 256 W Ex Wdec Wrange L A md E0 fu_inv ms0 U0 3000 [MEMSET] 8 _ HFI0 u0_eq
  ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
- exact (WINW E0 fu_inv (fun _ _ => eq_refl) SK0).
- exact (WINO E0 fu_inv (fun _ _ => eq_refl) SK0).
- exact Hh0.
- exact Hlz.
- intros E1 ms1 HFI1 HA1.
  assert (EA1 : forall n, (n < 210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
  pose proof HFI1 as (HS1 & _ & HMR1 & Hout1 & Hscr1 & HW1 & _).
  pose proof HS1 as ((HF1 & _) & _). pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as RR. change (sx_ss (bx_e U0)) with (bss U0) in RR.
  assert (G1 : getr (ms_regs ms1) 1%bv = Z_to_bv 64 FU_RA) by (rewrite (RR 1%bv); replace (sr_get _ _) with (SLit FU_RA) by (vm_compute; reflexivity); reflexivity).
  assert (G2 : getr (ms_regs ms1) 2%bv = Z_to_bv 64 (sp - 48)).
  { rewrite (RR 2%bv). replace (sr_get _ _) with (SOff 2 (-48)) by (vm_compute; reflexivity). cbn [sv_denot]. rewrite EA1 by lia.
    change (bv_unsigned (ew E0 2)) with (base_val E0 (Some 2%nat)). rewrite B2. reflexivity. }
  assert (Hspm : spZ (ms_regs ms1) = sp - 48) by (unfold spZ; rewrite G2; apply U64e; lia).
  assert (B21 : base_val E1 (Some 2%nat) = sp) by (cbn [base_val]; rewrite EA1 by lia; exact B2).
  assert (B101 : base_val E1 (Some 10%nat) = f) by (cbn [base_val]; rewrite EA1 by lia; exact B10).
  apply (FI_call API s0 E0 210 256 W Ex Wrange (S_memset0n 0) MEMSET (f, 424) L A md E1 U0 ms1 FU_RA 264%nat csm [] [] _
    (memset0n_holds API AX)); cbn [sc_stk sc_a sc_pre sc_fp sc_ret sc_exit S_memset0n].
  + intros ? ? ? [].
  + exact HFI1.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + lia.
  + vm_compute. reflexivity.
  + vm_compute. reflexivity.
  + exact G1.
  + unfold call_pre_k. rewrite Hspm.
    refine (conj HMR1 (conj HWF (conj Hbd (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))));
      [rewrite G1; vm_compute; reflexivity | rewrite Zminus_mod, Hsp16; reflexivity | lia | lia | | | | ].
    * intros x Hx. lia.
    * rewrite (RR 4%bv). replace (sr_get _ _) with (SOff 4 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. unfold E0. rewrite h_ew_r by lia. exact Htp.
    * intros x Hx. apply Hscr1. unfold scratch_k. right. exact Hx.
    * intros Hf'. congruence.
  + intros i v Hn Hi. destruct i as [|[|[|i]]]; cbn [nth_error] in Hn; [| | | destruct i; discriminate Hn];
      injection Hn as <-; match goal with |- getr _ ?r = _ => rewrite (RR r) end.
    * replace (sr_get _ _) with (SOff 10 0) by (vm_compute; reflexivity). rewrite denot_off0, EA1 by lia. exact W10.
    * replace (sr_get _ _) with (SLit 0) by (vm_compute; reflexivity). reflexivity.
    * replace (sr_get _ _) with (SLit 424) by (vm_compute; reflexivity). reflexivity.
  + split; [lia|]. split; [lia|]. split; [lia|]. split.
    * intros i Hi. cbn [h_mem]. apply HW1. unfold W. lia.
    * intros i Hi. cbn [h_L h_A]. exact (proj2 (Hfw i Hi)).
  + intros x Hx. unfold scratch_k. rewrite Hspm. lia.
  + intros x Hx. unfold scratch_k in Hx |- *. rewrite Hspm in Hx. change (s_regs s0) with regs. fold sp. lia.
  + intros L2 A2 regs2 mem2 md2 h' HMR2 OL OA Omd Om Hrt.
    destruct Hrt as ((SL & SA & Smd & Smem) & Hz & Hwc). cbn [h_L h_A h_md h_mem] in SL, SA, Smd, Smem.
    assert (EL : L2 = L) by congruence. assert (EA2 : A2 = A) by congruence. assert (Emd : md2 = md) by congruence.
    clear OL OA Omd. subst L2 A2 md2.
    assert (NS : forall x, 0 <= x < 2 ^ 64 -> ~ (errno_addr B <= x < errno_addr B + 4) -> ~ scratch_k B 0 (ms_regs ms1) x)
      by (intros x _ Hx; unfold scratch_k; rewrite Hspm; lia).
    exists (fun _ => Z_to_bv 64 0). split; [|split; [|split]].
    * intros x Hx Hn Hw' _. split; [intros []|]. exact (Smem x Hx Hw').
    * intros x Hx Hns. destruct (Wdec x) as [Hw'|Hw'].
      -- unfold W in Hw'. replace x with (f + (x - f)) by lia. apply Hwc. lia.
      -- apply (proj1 (proj2 (Smem x (Wrange x Hx) Hw'))). destruct Hx as [Hx|Hx]; [exact (Hscr1 x Hx) | contradiction].
    * assert (CB : combine (ss_mem (bss U0)) csm = [(nth 0 (ss_mem (bss U0)) fstk, ([], [])); (nth 1 (ss_mem (bss U0)) ffr, ([(0, 424)], [mkChunk 0 (CZero 424)]))])
        by (vm_compute; reflexivity).
      assert (SKU : skB U0 = SKF) by (vm_compute; reflexivity).
      assert (R0 : r_base (nth 0 (ss_mem (bss U0)) fstk) = Some 2%nat /\ r_lo (nth 0 (ss_mem (bss U0)) fstk) = -256 /\ r_hi (nth 0 (ss_mem (bss U0)) fstk) = 0)
        by (vm_compute; repeat split).
      assert (R1 : r_base (nth 1 (ss_mem (bss U0)) ffr) = Some 10%nat /\ r_wlo (nth 1 (ss_mem (bss U0)) ffr) = 0 /\ r_whi (nth 1 (ss_mem (bss U0)) ffr) = 424)
        by (vm_compute; repeat split).
      unfold reentry_obl. rewrite CB. split; [|split; [|split; [|split; [|split; [|split]]]]].
      -- intros r dr ad Hin o Ho Hd. destruct Hin as [Hq|[Hq|[]]]; injection Hq as Er Edr Ead; subst r dr ad.
         ++ cbn [r_base r_lo r_hi r_wlo r_whi] in Ho |- *. cbn [base_val] in *. rewrite ?B21.
            destruct (Om (sp + o) ltac:(lia) (NS (sp + o) ltac:(lia) ltac:(destruct ERRNO_LOW; lia))) as [O1 O2].
            destruct (Smem (sp + o) ltac:(lia) ltac:(lia)) as [S1 S2]. split; [congruence|]. rewrite S2. exact O2.
         ++ exfalso. cbn [r_base r_lo r_hi r_wlo r_whi] in Ho.
            assert (T : (0 <=? o) && (o <? 424) = true).
            { apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
            cbn in Hd. rewrite T in Hd. discriminate.
      -- intros r dr ad Hin o Ho Hd. destruct Hin as [Hq|[Hq|[]]]; injection Hq as Er Edr Ead; subst r dr ad.
         ++ cbn in Hd. discriminate.
         ++ cbn [r_base r_lo r_hi r_wlo r_whi] in Ho |- *. rewrite ?B101.
            apply (proj1 (proj2 (Om (f + o) ltac:(lia) (NS (f + o) ltac:(lia) ltac:(lia))))). apply Hwc. lia.
      -- intros r dr ad Hin. destruct Hin as [Hq|[Hq|[]]]; injection Hq as Er Edr Ead; subst r dr ad; [constructor|].
         cbn [r_base] in *. rewrite ?B101. constructor; [|constructor].
         intros i Hi. cbn [c_len c_val cv_len c_off] in Hi |- *. cbn [cbyte]. eexists. split; [reflexivity|].
         rewrite <- (proj1 (Om (f + 0 + i) ltac:(lia) (NS (f + 0 + i) ltac:(lia) ltac:(lia)))). rewrite Z.add_0_r. exact (Hz i ltac:(lia)).
      -- constructor.
      -- exact I.
      -- intros r y _ [].
      -- exact I.
    * intros ms' HFI'. change (post_bx U0 FU_RA 264 csm [] []) with U1 in HFI'.
      set (E2 := env_post E1 264 regs2 (fun _ => Z_to_bv 64 0)) in *.
      assert (EA2 : forall n, (n < 210)%nat -> ew E2 n = ew E0 n)
        by (intros n Hn; unfold E2; rewrite (proj1 (env_post_agree E1 264 regs2 _) n ltac:(lia)); apply EA1; exact Hn).
      apply (FI_seg API AX futbl futbl_ok_z s0 E0 210 256 W Ex Wdec Wrange L A md E2 U1 ms' U2 3000 [FU_RET] 8 _ HFI' u2_eq
        ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
      -- exact (WINW E2 U1 EA2 ltac:(vm_compute; reflexivity)).
      -- exact (WINO E2 U1 EA2 ltac:(vm_compute; reflexivity)).
      -- exact Hh0.
      -- exact Hlz.
      -- intros E3 ms3 HFI3 HA3.
         assert (EA3 : forall n, (n < 210)%nat -> ew E3 n = ew E0 n)
           by (intros n Hn; rewrite (proj1 HA3 n ltac:(vm_compute; lia)); apply EA2; exact Hn).
         apply (FI_ret API futbl futbl_ok_z s0 E0 210 256 W Ex L A md E3 U2 ms3 _ HFI3 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
         ++ replace (sr_get (ss_regs (bss U2)) 1%bv) with (SOff 1 0) by (vm_compute; reflexivity).
            rewrite denot_off0, EA3 by lia. unfold E0. rewrite h_ew_r by lia. reflexivity.
         ++ exact Hret.
         ++ intros r Hr. unfold callee_saved in Hr.
            assert (Hn : exists n : nat, r = Z.of_nat n /\ (n < 32)%nat) by (exists (Z.to_nat r); lia).
            destruct Hn as (n & -> & Hn).
            assert (Hv : sr_get (ss_regs (bss U2)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
            { assert (Hc : n = 2%nat \/ n = 3%nat \/ n = 4%nat \/ n = 8%nat \/ n = 9%nat \/ (18 <= n <= 27)%nat) by lia.
              destruct Hc as [->|[->|[->|[->|[->|Hc]]]]]; try (vm_compute; reflexivity).
              do 18 (destruct n as [|n]; [lia|]). do 10 (destruct n as [|n]; [vm_compute; reflexivity|]). lia. }
            rewrite Hv, denot_off0, EA3 by lia. unfold E0. apply h_ew_r. exact Hn.
         ++ exact Hh0.
         ++ exact Hlz.
         ++ intros s' SL' SA' Smd' Smem' Sregs' Hstd Hscr' HW' Hout'.
            pose proof HFI3 as (HS3 & _). pose proof HS3 as ((HF3 & _) & _).
            pose proof HF3 as (_ & _ & _ & _ & _ & _ & _ & HM3 & _).
            set (memF := ms_mem ms3) in *.
            set (eA := errno_addr B).
            set (hF := HS L A (mmerge (sp - 256) sp mem (mmerge eA (eA + 4) mem memF)) md).
            assert (HPS : forall y, f <= y < f + 424 -> mmerge (sp - 256) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 y) = memF (Z_to_bv 64 y)).
            { intros y Hy. assert (Hy' : 0 <= y < 2 ^ 64) by lia.
              rewrite mmerge_out by (rewrite U64e by exact Hy'; lia).
              apply mmerge_out. rewrite U64e by exact Hy'. unfold eA. lia. }
            assert (Hrf : In (nth 1 (ss_mem (bss U2)) ffr) (ss_mem (bss U2))) by (apply nth_In; vm_compute; lia).
            assert (Pb : r_base (nth 1 (ss_mem (bss U2)) ffr) = Some 10%nat) by (vm_compute; reflexivity).
            destruct (mem_ok_region zsegs E3 memF _ _ HM3 Hrf) as (_ & _ & _ & Hcf).
            rewrite Pb in Hcf. assert (B103 : base_val E3 (Some 10%nat) = f) by (cbn [base_val]; rewrite EA3 by lia; exact B10).
            rewrite B103 in Hcf.
            (* the frame bytes of hF are memF's *)
            assert (Hcf' : Forall (chunk_ok zsegs E3 (h_mem hF) f) fin_chunks).
            { unfold fin_chunks. rewrite Forall_forall in Hcf |- *. intros ch Hch i Hi. destruct (Hcf ch Hch i Hi) as (bb & Q1 & Q2).
              exists bb. split; [exact Q1|]. unfold mbyte in Q2 |- *. cbn [h_mem hF].
              (* every chunk of the frame region lies in [f, f + 424) *)
              assert (Hin : 0 <= c_off ch /\ c_off ch + c_len ch <= 424).
              { assert (C : forallb (fun c => (0 <=? c_off c) && (c_off c + c_len c <=? 424)) (r_chunks (nth 1 (ss_mem (bss U2)) ffr)) = true)
                  by (vm_compute; reflexivity).
                rewrite forallb_forall in C. specialize (C ch Hch). apply andb_prop in C as [C1 C2]. apply Z.leb_le in C1, C2. lia. }
              rewrite HPS by lia. exact Q2. }
            exists s'. left. split; [reflexivity|].
            split; [exact Hstd|]. split; [exact Hscr'|].
            exists hF. split.
            ** split; [rewrite SL'; reflexivity|]. split; [rewrite SA'; reflexivity|]. split; [rewrite Smd'; reflexivity|].
               intros a Ha Hn. unfold scratch_k in Hn. cbn [s_regs s0 sc_stk S_frame_unref_nobuf] in Hn. unfold FU_STK in Hn. fold sp in Hn.
               assert (Q : mmerge (sp - 256) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
               { rewrite mmerge_out by (rewrite U64e by exact Ha; lia). apply mmerge_out. rewrite U64e by exact Ha. unfold eA. lia. }
               rewrite Smem'. destruct (mb_eq' memF _ a Q) as [Q1 Q2]. cbn [h_mem hF]. split; [exact Q1 | tauto].
            ** cbn [sc_ret S_frame_unref_nobuf]. split; [|split].
               --- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [h_mem hF hs s0 s_mem].
                   intros a Ha Hn. destruct (zdec_e (sp - 256) a sp) as [Wq|Wq].
                   { apply mb_eq'. apply mmerge_in. rewrite U64e by exact Ha. exact Wq. }
                   destruct (zdec_e eA a (eA + 4)) as [Er|Er].
                   { apply mb_eq'. rewrite mmerge_out by (rewrite U64e by exact Ha; exact Wq). apply mmerge_in. rewrite U64e by exact Ha. exact Er. }
                   assert (Q : mmerge (sp - 256) sp mem (mmerge eA (eA + 4) mem memF) (Z_to_bv 64 a) = memF (Z_to_bv 64 a)).
                   { rewrite mmerge_out by (rewrite U64e by exact Ha; exact Wq). apply mmerge_out. rewrite U64e by exact Ha. exact Er. }
                   destruct (mb_eq' memF _ _ Q) as [Q1 Q2].
                   destruct (Hout' a Ha ltac:(unfold scratch_k; change (s_regs s0) with regs; fold sp; unfold eA in Er; lia) Hn ltac:(unfold Ex; tauto)) as [Q3 Q4].
                   rewrite Smem' in Q3, Q4. cbn [s_mem s0] in Q3, Q4. split; [congruence|]. rewrite Q4. exact Q2.
               --- apply (dflt_of_chunks E3 (h_mem hF) f hF eq_refl Hcf'); [rewrite EA3 by lia; exact W10 | lia].
               --- intros i Hi. unfold writable_at, wview. cbn [h_mem hF]. rewrite HPS by lia.
                   pose proof (HW' (f + i) ltac:(unfold W; lia)) as Hw'. rewrite Smem' in Hw'. exact Hw'.
Qed.
End c.
End NativeWorldImage.
Print Assumptions frame_unref_holds.
