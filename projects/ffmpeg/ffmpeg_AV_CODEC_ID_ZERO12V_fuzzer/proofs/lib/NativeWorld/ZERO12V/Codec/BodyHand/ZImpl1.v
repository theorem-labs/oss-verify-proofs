(* SCRATCH, runtime receipt pending. Entry-independent thirteen-word restore and writable caller-frame lift; adapted from V210X VImpl1. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ZdenBase FnBaseH LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZEpi.
Import ListNotations.
Open Scope Z_scope.

Definition xs4 (w ht d sz : Z) : nat -> word :=
  fun i => match i with 0 => Z_to_bv 64 w | 1 => Z_to_bv 64 ht | 2 => Z_to_bv 64 d | 3 => Z_to_bv 64 sz | _ => Z_to_bv 64 0 end%nat.
Lemma ent_regs_h : ent_regs = h_regs. Proof. vm_compute. reflexivity. Qed.

Definition env_rs13 (regs fr : bvmap 5 word) (sv : nat -> word) : env :=
  mkEnv (fun n => if Nat.leb 20 n && Nat.ltb n 52 then getr regs (Z_to_bv 5 (Z.of_nat (n - 20)))
                  else if Nat.leb 61 n && Nat.ltb n 74 then sv (n - 61)%nat
                  else if Nat.leb 100 n && Nat.ltb n 132 then reg_get fr (Z_to_bv 5 (Z.of_nat (n - 100)))
                  else Z_to_bv 64 0)
        (fun _ => []).
Lemma rs13_regs_ok : forall regs fr sv, regs_ok (env_rs13 regs fr sv) post_regs regs.
Proof.
intros regs fr sv r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get post_regs r) in change (getr rr r = sv_denot (env_rs13 regs fr sv) v) end;
  first [reflexivity | rewrite denot_off0; reflexivity] |]).
lia.
Qed.
Lemma rs13_fregs_ok : forall regs fr sv, fregs_ok (env_rs13 regs fr sv) frs fr.
Proof.
intros regs fr sv r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- reg_get ?rr ?r = _ =>
    let v := eval vm_compute in (sfr_get frs r) in change (reg_get rr r = sv_denot (env_rs13 regs fr sv) v) end;
  rewrite denot_off0; reflexivity |]).
lia.
Qed.

(* the restore pattern of every ret leaf of decode_frame *)
Definition epi_pat13 : list sv :=
  [SOff 73 0; SOff 22 176; SOff 23 0; SOff 24 0; SOff 72 0; SOff 71 0;
   SOff 70 0; SOff 69 0; SOff 68 0; SOff 67 0; SOff 66 0; SOff 65 0;
   SOff 64 0; SOff 63 0; SOff 62 0; SOff 61 0].
Definition epi_regs_of (sr : list sv) : list sv :=
  map (fun i => nth i sr (SLit 0)) [1; 2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Definition epi_atoms13 : list nat := [22; 23; 24; 61; 62; 63; 64; 65; 66; 67; 68; 69; 70; 71; 72; 73]%nat ++ seq 100 32.
Section lv. Context {fx : FPState}.
Lemma epi_leaves : length rsLeaves = 1%nat /\ length rfLeaves = 1%nat /\
  epi_regs_of (ss_regs (bss (nth 0 rsLeaves rs_inv))) = epi_pat13 /\ epi_regs_of (ss_regs (bss (nth 0 rfLeaves rf_inv))) = epi_pat13 /\
  epi_regs_of (ss_regs (bss QE)) = epi_pat13.
Proof. vm_compute. repeat split. Qed.
End lv.
Lemma epi_lt200 : forall n, In n epi_atoms13 -> (n < 200)%nat.
Proof. intros n Hn. unfold epi_atoms13 in Hn. apply in_app_iff in Hn as [Hn|Hn]; [cbn in Hn; lia | apply in_seq in Hn; lia]. Qed.

(* the saved words, in stack order (offsets 8..56 from the callee-frame sp): s5, s4, s3, s2, s1, s0, ra *)
Definition sv13 (regs : bvmap 5 word) : nat -> word :=
  fun j => match j with
  | 0 => getr regs 27%bv | 1 => getr regs 26%bv | 2 => getr regs 25%bv | 3 => getr regs 24%bv
  | 4 => getr regs 23%bv | 5 => getr regs 22%bv | 6 => getr regs 21%bv | 7 => getr regs 20%bv
  | 8 => getr regs 19%bv | 9 => getr regs 18%bv | 10 => getr regs 9%bv | 11 => getr regs 8%bv
  | _ => getr regs 1%bv end%nat.

Ltac epi_case Lf Hp R3 EVr k r :=
  rewrite (R3 _); change (sr_get (ss_regs (bss Lf)) (Z_to_bv 5 r)) with (nth k (epi_regs_of (ss_regs (bss Lf))) (SLit 0)); rewrite Hp;
  cbn [nth epi_pat13]; rewrite EVr by (cbn; tauto); unfold env_rs13; cbn [ew];
  cbv [andb Nat.leb Nat.ltb Nat.sub Z.of_nat Pos.of_succ_nat Pos.succ].

Lemma epi_regs13 : forall (E3 : env) (Lf : bx) (regs regs1 regs2 regs3 : bvmap 5 word) (fr2 : bvmap 5 word),
  epi_regs_of (ss_regs (bss Lf)) = epi_pat13 ->
  regs_ok E3 (ss_regs (bss Lf)) regs3 ->
  (forall n, In n epi_atoms13 -> ew E3 n = ew (env_rs13 regs2 fr2 (sv13 regs)) n) ->
  (forall r, In r [3; 4] -> getr regs2 (Z_to_bv 5 r) = getr regs (Z_to_bv 5 r)) ->
  spZ regs2 + 176 = spZ regs ->
  regs_preserved regs regs3.
Proof.
intros E3 Lf regs regs1 regs2 regs3 fr2 Hp R3 EV G1 Hsp r Hr.
assert (EVr : forall n, In n epi_atoms13 -> sv_denot E3 (SOff n 0) = ew (env_rs13 regs2 fr2 (sv13 regs)) n)
  by (intros n Hn'; rewrite denot_off0; apply EV; exact Hn').
unfold callee_saved in Hr.
assert (Hc : r = 2 \/ r = 3 \/ r = 4 \/ r = 8 \/ r = 9 \/ r = 18 \/ r = 19 \/ r = 20 \/ r = 21 \/ r = 22 \/ r = 23 \/
             r = 24 \/ r = 25 \/ r = 26 \/ r = 27) by lia.
destruct Hc as [->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]]]]]]].
- rewrite (R3 _). change (sr_get (ss_regs (bss Lf)) (Z_to_bv 5 2)) with (nth 1 (epi_regs_of (ss_regs (bss Lf))) (SLit 0)). rewrite Hp. cbn [nth epi_pat13].
  cbn [sv_denot]. rewrite EV by (cbn; tauto). unfold env_rs13. cbn [ew]. cbv [andb Nat.leb Nat.ltb Nat.sub].
  etransitivity; [|apply Z_to_bv_bv_unsigned]. f_equal. exact Hsp.
- epi_case Lf Hp R3 EVr 2%nat 3. apply G1. cbn; tauto.
- epi_case Lf Hp R3 EVr 3%nat 4. apply G1. cbn; tauto.
- epi_case Lf Hp R3 EVr 4%nat 8. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 5%nat 9. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 6%nat 18. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 7%nat 19. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 8%nat 20. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 9%nat 21. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 10%nat 22. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 11%nat 23. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 12%nat 24. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 13%nat 25. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 14%nat 26. unfold sv13. f_equal; apply bv_eq; reflexivity.
- epi_case Lf Hp R3 EVr 15%nat 27. unfold sv13. f_equal; apply bv_eq; reflexivity.
Qed.

(* the FP registers: carried as atoms 100..131 *)
Lemma epi_fp13 : forall (E3 : env) (Lf : bx) (fr0 fr2 fr3 regs2 : bvmap 5 word) sv,
  fregs_ok E3 (ss_fregs (bss Lf)) fr3 -> ss_fregs (bss Lf) = frs ->
  (forall n, In n epi_atoms13 -> ew E3 n = ew (env_rs13 regs2 fr2 sv) n) ->
  (forall r, reg_get fr2 r = reg_get fr0 r) ->
  forall r, reg_get fr3 r = reg_get fr0 r.
Proof.
intros E3 Lf fr0 fr2 fr3 regs2 sv H3 Hf EV F20 r.
pose proof (ridx_lt32 r) as Hr.
rewrite (H3 r), Hf, frs_get, denot_off0, EV by (unfold epi_atoms13; apply in_app_iff; right; apply in_seq; lia).
unfold env_rs13. cbn [ew].
destruct (Nat.leb 20 (100 + ridx r) && Nat.ltb (100 + ridx r) 52) eqn:X1;
  [apply andb_prop in X1 as [_ X1]; apply Nat.ltb_lt in X1; lia|].
destruct (Nat.leb 61 (100 + ridx r) && Nat.ltb (100 + ridx r) 68) eqn:X3;
  [apply andb_prop in X3 as [_ X3]; apply Nat.ltb_lt in X3; lia|].
replace (Nat.leb 100 (100 + ridx r) && Nat.ltb (100 + ridx r) 132) with true
  by (symmetry; apply andb_true_intro; split; [apply Nat.leb_le | apply Nat.ltb_lt]; lia).
replace (100 + ridx r - 100)%nat with (ridx r) by lia. rewrite ridx_bv. apply F20.
Qed.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

Section e. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Variables GBS PAD : Z.

End e.

Lemma mem_ok_one : forall E m r, region_wf r = true -> region_ok zsegs E m r -> mem_ok zsegs E m [r].
Proof. intros E m r Hw Hr. split; [cbn; rewrite Hw; reflexivity| split; [constructor; [exact Hr| constructor]| split; exact I]]. Qed.

(* the state at a call's return point, from the registers and the thirteen saved words of the frame *)
Lemma rs_lift13 {fx : FPState} : forall regs mem sv (pc : Z) (G : facts),
  frm_zero fp_csr -> 0 <= spZ regs -> spZ regs + 176 <= 2 ^ 64 ->
  (forall o, 0 <= o < 72 -> writable_at zsegs mem (spZ regs + o)) ->
  (forall j, (j < 13)%nat -> fld8 mem (spZ regs + 72 + 8 * Z.of_nat j) (bv_unsigned (sv j))) ->
  facts_ok (env_rs13 regs fp_regs sv) G ->
  st_okB zsegs (env_rs13 regs fp_regs sv) (BX (SX (mkSST pc post_regs frs [stk176] None G) (XS [] [])) [] [] [] FL)
    (mkst regs (Z_to_bv 64 pc) mem (seg_rom zsegs)).
Proof.
intros regs mem sv pc G Hfrm H0 H48 Hwr Hw HG.
set (E := env_rs13 regs fp_regs sv).
assert (B2 : base_val E (Some (rA 2)) = spZ regs) by reflexivity.
split; [split|].
- unfold st_okF. cbn [bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
  split; [apply rs13_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfrm|].
  split; [reflexivity|]. split; [apply rs13_regs_ok|]. split; [|exact HG].
  apply mem_ok_one; [reflexivity|]. unfold region_ok. cbn [stk176 r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B2.
  split; [lia|]. split; [lia|]. split; [exact Hwr|].
  apply Forall_forall. intros ch Hin. apply in_map_iff in Hin as (j & <- & Hj). apply in_seq in Hj.
  assert (Ej : ew E (61 + j) = Z_to_bv 64 (bv_unsigned (sv j))).
  { rewrite Z_to_bv_bv_unsigned. unfold E, env_rs13. cbn [ew].
    destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]; try lia; reflexivity. }
  apply (chunk8_ok E mem (spZ regs) _ _ (bv_unsigned (sv j))); [apply bv_unsigned_in_range | exact Ej |].
  replace (spZ regs + (72 + 8 * Z.of_nat j)) with (spZ regs + 72 + 8 * Z.of_nat j) by lia.
  apply Hw. lia.
- split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
- split; [constructor|]. split; constructor.
Qed.
End NativeWorldImage.
