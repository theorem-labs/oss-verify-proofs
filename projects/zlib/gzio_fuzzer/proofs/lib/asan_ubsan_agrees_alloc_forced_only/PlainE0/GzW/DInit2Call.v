(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 94501519f476311f4da46b1e3f700f28 *)
                                                  
(** * GzW.DInit2Call — deflateInit2_ (0x18698) on gzio_fuzzer's image, as a call contract
(* reloc_lits: moved to the unpatched link (inv3) *)

    gz_init's call: deflateInit2_(strm, level, Z_DEFLATED, 31, 8, strategy, "1.3.1", 112).  The machine segments
    are [DInit2.dinit2_prefix], [DInit2b]'s (between the allocations) and [DInit2c.dinit2_last_ok] (the success tail
    with the tail-called deflateReset); the five allocations are zcalloc -> malloc calls, the Z_MEM_ERROR path calls
    deflateEnd ([DEnd.dend_callK]).  The model is [DInstance.gd_init2_of] with the gz layer's malloc / free / fresh. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Frame SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require Import DInit2 DInitKit DInit2b DInit2c DInstance ZAlloc DEnd DEndBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DInit2Call () := KReplay.lz_vm "##hoI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list!sF?prod!sF/!u@4Z!sd?bool00C<9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only7PlainE03GzW:DInit2Call!s1-3Mid5carry!tf25Logic3and00C!x+@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3add!siA;bv_unsigned!xv>Z03!xQG1K!x/A1C9!w%m2Gz;GzContracts5keeps!t/o3Lib5Image5pseg!t&t3Mem7mem_inv!u-tFrame3stk!t$s4Step8rw_cells!x_B2I!uNsCells4cell00K!t'~1!{t@2!vtpGzW7!~w%b;dinit_priv2!|;r5GzRel7zs_head!vZ~05!y+<3nat!#8|-!sE71!vz{7!vz%A!#;6?!tLt9DInstance3cs0!uR{8!uR%D1!t/~!t/$!u8p1P7Z_dview8!sI$_onC4!#:j%5Lists4List4incl!{tx5fp_ofK!#?=@1!#>W~!#>W88owned_OP!#;wtDeflCalls!t2&inK!#?f;1!#:5yivlC!tC78eq_ind_r!#@`;2le!sB<>pow_pos_nonneg!sj>t!#8'?1!#B-<pow!#C474True00!s_<:pow!te&!w482eq01!#Ev;:comparison!t2>7!sL%eI!|P'9micromega:ZM!s1';!s\%!x:$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#I3<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#HH-!uq81!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!tB=bool!zj4!{+,0!t:A=!t:0C!yw<4find!#NO~!#NO9EUSPm!#5Lx7outside!#=8qP6GzCall;keeps_trans!#>Cr4DEnd9!t/%mix!u8z:!t/%incl!#4F?3!sD@1!#4FE8!{E<!#W1&2K!#85<1!#:Z76!#:Z$!v:z>!#N/&!sS%!#8S;6of_natC!#ITw:!tP%size!}p6;ZifyClasses7rew_iff!sMB9and_morph!#>M8iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!#:R;3na!#</H5!sJF3!z1z!#Ha+!#3Tv!yb&keep!t-x?!#F\&_shrink!wwB;!zo&_revC;!#9m~!#9m2:!w,%keep!#>NH!y&7!#Cg:2!syD5Psatz06!sOK2!tLN!#B$E7".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** 1.4: the model's state bytes (the fresh block past deflateInit2_'s memset) are the machine's [DInit2b.jkz] *)
Lemma gz_bytes_zero_past8 : forall jks : list byte, gz_bytes (zero_past8 (map bv_unsigned jks)) = jkz jks.
Proof.
  intros jks. unfold zero_past8, jkz, sub, gz_bytes. rewrite map_app, map_repeat, <- firstn_map.
  change (map (Z_to_bv 8) (map bv_unsigned jks)) with (gz_bytes (map bv_unsigned jks)). rewrite GzCall.gz_bytes_unsigned.
  reflexivity.
Qed.

(** deflateInit2_'s state is not finished (GZIP_STATE) *)
Lemma dinitG2_live : forall G cs lv sg, ds_status (dinitG2_of G cs lv sg) <> FINISH_STATE.
Proof.
  intros G cs lv sg. unfold dinitG2_of.
  change (ds_status (dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs 2 15 8 lv sg 8)) with GZIP_STATE.
  unfold GZIP_STATE, FINISH_STATE. lia.
Qed.

(** gd_init2_of's parameter check is deflateInit2_'s ([DInit2.dinit_ok]) *)
Lemma init2_cond : forall level strategy,
  ((if level =? Z_DEFAULT_COMPRESSION then 6 else level) <? 0) || (9 <? (if level =? Z_DEFAULT_COMPRESSION then 6 else level))
  || (strategy <? 0) || (Z_FIXED <? strategy) = negb (dinit_ok level strategy).
Proof.
  intros level strategy. unfold dinit_ok, dinit_lv, Z_DEFAULT_COMPRESSION, Z_FIXED.
  rewrite !Z.ltb_antisym, !negb_andb. reflexivity.
Qed.

Lemma Z_to_le_bytes_inv' : forall n (bs : list byte), length bs = n -> Z_to_le_bytes n (bytes_le_to_Z bs) = bs.
Proof. intros n bs <-. apply Z_to_le_bytes_inv. Qed.

(** 24 unknown bytes as the stream's last cells (data_type, its pad, adler, reserved) *)
Lemma cb24_split : forall m A (bs : list byte), length bs = 24%nat -> rw_cells psegs m A [CB 24 bs] ->
  exists dt0 p30 adl0 resv0, rw_cells psegs m A [C4 dt0; CB 4 p30; C8 adl0; C8 resv0].
Proof.
  intros m A bs L H.
  exists (wz (bytes_le_to_Z (firstn 4 bs))), (firstn 4 (skipn 4 bs)), (wz (bytes_le_to_Z (firstn 8 (skipn 8 bs)))),
         (wz (bytes_le_to_Z (skipn 16 bs))).
  apply (DInitKit.rw_cells_recast' m A [CB 24 bs] _ H).
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [rewrite length_firstn, length_skipn; lia|]. repeat split.
  - cbn [cells_bytes cbytes]. rewrite DInitKit.le4_Z, !DInitKit.le8_Z.
    rewrite !Z_to_le_bytes_inv' by (rewrite ?length_firstn, ?length_skipn; lia).
    clear H. do 24 (destruct bs as [|? bs]; [discriminate L|]). destruct bs; [reflexivity| discriminate L].
Qed.

Lemma dinit_ok_ranges : forall level strategy, dinit_ok level strategy = true ->
  0 <= dinit_lv level <= 9 /\ 0 <= strategy <= 4.
Proof. intros level strategy H. unfold dinit_ok in H. rewrite !andb_true_iff, !Z.leb_le in H. lia. Qed.

Lemma init2_bad : forall {St ptr : Type} (mal : Z -> @M St (option ptr)) (fre : option ptr -> @M St unit)
    (fresh : ptr -> Z -> @M St (list Z)) level strategy,
  dinit_ok level strategy = false -> gd_init2_of mal fre fresh level strategy = mret (inr Z_STREAM_ERROR).
Proof. intros St ptr mal fre fresh level strategy H. unfold gd_init2_of. cbv zeta. rewrite init2_cond, H. reflexivity. Qed.

(** gd_init2_of past the parameter check, in pieces (one per allocation) *)
Section Pieces.
Context {St ptr : Type}.
Variables (mal : Z -> @M St (option ptr)) (fre : option ptr -> @M St unit) (fresh : ptr -> Z -> @M St (list Z)).

Definition i2_end (p0 : ptr) (j0 : list Z) (lv sg : Z) (rw rp rh rb : option ptr) (jw jp jh jb : list Z)
    : @M St (dstate ptr + Z) :=
  match rw, rp, rh, rb with
  | Some pw, Some pp, Some ph, Some pb =>
      mret (inl (mkDState (dinitG2_of (G5 (gz_bytes (zero_past8 j0)) (gz_bytes jw) (gz_bytes jp) (gz_bytes jh) (gz_bytes jb)) cs0 lv sg)
                          p0 pw pp ph pb))
  | _, _, _, _ =>
      mbind (DInstance.ofree fre rb) (fun _ => mbind (DInstance.ofree fre rh) (fun _ => mbind (DInstance.ofree fre rp) (fun _ =>
      mbind (DInstance.ofree fre rw) (fun _ => mbind (fre (Some p0)) (fun _ => mret (inr Z_MEM_ERROR))))))
  end.
Definition i2_b p0 j0 lv sg rw rp rh jw jp jh : @M St (dstate ptr + Z) :=
  mbind (mal 65536) (fun rb => mbind (DInstance.ofresh fresh rb 65536) (fun jb => i2_end p0 j0 lv sg rw rp rh rb jw jp jh jb)).
Definition i2_h p0 j0 lv sg rw rp jw jp : @M St (dstate ptr + Z) :=
  mbind (mal 65536) (fun rh => mbind (DInstance.ofresh fresh rh 65536) (fun jh => i2_b p0 j0 lv sg rw rp rh jw jp jh)).
Definition i2_p p0 j0 lv sg rw jw : @M St (dstate ptr + Z) :=
  mbind (mal 65536) (fun rp => mbind (DInstance.ofresh fresh rp 65536) (fun jp => i2_h p0 j0 lv sg rw rp jw jp)).
Definition i2_w p0 j0 lv sg : @M St (dstate ptr + Z) :=
  mbind (mal 65536) (fun rw => mbind (DInstance.ofresh fresh rw 65536) (fun jw => i2_p p0 j0 lv sg rw jw)).
Definition init2_body (lv sg : Z) : @M St (dstate ptr + Z) :=
  mbind (mal 5968) (fun r0 =>
  match r0 with
  | None => mret (inr Z_MEM_ERROR)
  | Some p0 => mbind (fresh p0 5968) (fun j0 => i2_w p0 j0 lv sg)
  end).

Definition allS (rw rp rh rb : option ptr) : bool :=
  match rw, rp, rh, rb with Some _, Some _, Some _, Some _ => true | _, _, _, _ => false end.

Definition i2_fail (p0 : ptr) (rw rp rh rb : option ptr) : @M St (dstate ptr + Z) :=
  mbind (DInstance.ofree fre rb) (fun _ => mbind (DInstance.ofree fre rh) (fun _ => mbind (DInstance.ofree fre rp) (fun _ =>
  mbind (DInstance.ofree fre rw) (fun _ => mbind (fre (Some p0)) (fun _ => mret (inr Z_MEM_ERROR)))))).

Lemma i2_end_fail : forall p0 j0 lv sg rw rp rh rb jw jp jh jb, allS rw rp rh rb = false ->
  i2_end p0 j0 lv sg rw rp rh rb jw jp jh jb = i2_fail p0 rw rp rh rb.
Proof. intros p0 j0 lv sg [?|] [?|] [?|] [?|] jw jp jh jb H; try discriminate H; reflexivity. Qed.

Lemma allS_false : forall rw rp rh rb, allS rw rp rh rb = false -> rw = None \/ rp = None \/ rh = None \/ rb = None.
Proof. intros [?|] [?|] [?|] [?|] H; try discriminate H; auto. Qed.

Lemma allS_true : forall rw rp rh rb, allS rw rp rh rb = true ->
  exists pw pp ph pb, rw = Some pw /\ rp = Some pp /\ rh = Some ph /\ rb = Some pb.
Proof. intros [pw|] [pp|] [ph|] [pb|] H; try discriminate H. exists pw, pp, ph, pb. auto. Qed.

Lemma init2_good : forall level strategy,
  dinit_ok level strategy = true -> gd_init2_of mal fre fresh level strategy = init2_body (dinit_lv level) strategy.
Proof. intros level strategy H. unfold gd_init2_of. cbv zeta. rewrite init2_cond, H. reflexivity. Qed.
End Pieces.

Section DInit2Call.
Context {St ptr IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable dinv : deflate_state -> Prop.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Local Notation call := (call_contract psegs env frame).

Definition malloc16_spec : Prop :=
  forall (O : list (ptr * Z)) (n : Z), 0 < n < 2 ^ 32 ->
  call (cpc_of CMalloc) (cstack_of CMalloc) O (gmalloc gops n) [] (fp_of addr O)
    (fun r => match r with Some p => (p, n) :: O | None => O end)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz n)
    (fun r _ m' a0' =>
       match r with
       | None => a0' = wz 0
       | Some p =>
           a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ addr p mod 16 = 0 /\ wr_at psegs m' (addr p) n
           /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs m' (addr p) bs)
           /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).

Hypothesis CPC_MALLOC : cpc_of CMalloc = 0x24958.
Hypothesis CPC_FREE : cpc_of CFree = 0x24818.
Hypothesis MALLOC : malloc16_spec.
Hypothesis FREE : free_spec psegs gops cpc_of cstack_of addr env frame.
Hypothesis FRESH : gfresh_spec psegs gops addr.
Hypothesis L_mi : law_mem_inv psegs env.
Hypothesis L_stk : law_stk psegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write psegs addr env frame.
Hypothesis L_push : law_push psegs addr env.
Hypothesis L_pop : law_pop psegs env.
Hypothesis L_loc : law_frame_local psegs env frame.
Hypothesis L_refl : law_frame_refl frame.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x60000.
Hypothesis L_loimg : law_lo_img env 0x60000.
(** owned blocks are not at address 0 (GzEnv.g_owned_pos) *)
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
Hypothesis DINV_INIT : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  0 <= lv <= 9 -> 0 <= strategy <= 4 -> dinv (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).

(** zcalloc(opaque, items, size) = malloc(items * size), with malloc16_spec *)
Lemma zcalloc16 : forall (O : list (ptr * Z)) (items size : Z),
  0 <= items < 2 ^ 32 -> 0 <= size < 2 ^ 32 -> 0 < items * size < 2 ^ 32 ->
  call Z_ZCALLOC (cstack_of CMalloc) O (gmalloc gops (items * size)) [] (fp_of addr O)
    (fun r => match r with Some p => (p, items * size) :: O | None => O end)
    (fun _ _ _ _ _ a1 a2 _ _ _ _ _ => a1 = wz items /\ a2 = wz size)
    (fun r _ m' a0' =>
       match r with
       | None => a0' = wz 0
       | Some p =>
           a0' = wz (addr p) /\ 0 < addr p /\ addr p + items * size < 2 ^ 63 /\ addr p mod 16 = 0
           /\ wr_at psegs m' (addr p) (items * size)
           /\ (exists bs : list byte, Z.of_nat (length bs) = items * size /\ bytes_at psegs m' (addr p) bs)
           /\ Forall (fun iv => addr p + items * size <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).
Proof.
  intros O items size HI HS HN. unfold call_contract.
  intros until lo. intros ENV [-> ->] LO SP16 FRM.
  eapply implM_evt with (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (items * size)) (wz items) (wz size)
                                                      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                                 F (wz 0x24958) fc None m (seg_rom psegs)).
  - unfold Z_ZCALLOC. zstep. zstep. zstep. zstep.
    replace (Z.land (size * items) 4294967295) with (items * size)
      by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small; nia).
    apply evt_done. reflexivity.
  - intros ms' ->. rewrite <- CPC_MALLOC. eapply (MALLOC O (items * size)); [lia| exact ENV| reflexivity| exact LO| exact SP16| exact FRM].
Qed.

(** The model learns a fresh block's bytes from memory, with no step. *)
Lemma implM_fresh : forall {B : Type} p n (k : list Z -> @M St B) s Q ms bs,
  bytes_at psegs (ms_mem ms) (addr p) (gz_bytes bs) -> zlen bs = n -> Forall (fun c => 0 <= c < 256) bs ->
  implM psegs (k bs) s Q ms -> implM psegs (mbind (gfresh gops p n) k) s Q ms.
Proof.
  intros B p n k s Q ms bs Hb Hn Hr Hk. eapply implM_bind.
  - apply (FRESH p n s (fun bs' s' ms' => bs' = bs /\ s' = s /\ ms' = ms) ms bs Hb Hn Hr). auto.
  - intros a s' ms' (-> & -> & ->). exact Hk.
Qed.

(** A TRY'd fresh: the bytes of a non-NULL block, none for NULL. *)
Lemma implM_ofresh : forall {B : Type} (r : option ptr) n (k : list Z -> @M St B) s Q ms,
  (match r with None => True | Some p => exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at psegs (ms_mem ms) (addr p) bs end) ->
  (forall j, (match r with None => j = [] | Some p => zlen j = n /\ bytes_at psegs (ms_mem ms) (addr p) (gz_bytes j) end) ->
     implM psegs (k j) s Q ms) ->
  implM psegs (mbind (DInstance.ofresh (gfresh gops) r n) k) s Q ms.
Proof.
  intros B r n k s Q ms H HK. destruct r as [p|].
  - destruct H as (bs & L & BB).
    assert (ZL : zlen (map bv_unsigned bs) = n) by (unfold zlen; rewrite length_map; lia).
    apply (implM_fresh p n k s Q ms (map bv_unsigned bs)); [rewrite GzCall.gz_bytes_unsigned; exact BB| exact ZL|
      apply GzCall.unsigned_bytes_range|].
    apply HK. split; [exact ZL| rewrite GzCall.gz_bytes_unsigned; exact BB].
  - apply (HK []). reflexivity.
Qed.

(** A zcalloc call (malloc of items * size) inside deflateInit2_, continued from its return. *)
Lemma call_zcalloc : forall {B : Type} (k : option ptr -> @M St B) (Q : B -> St -> machine_state -> Prop)
    (O : list (ptr * Z)) (items size : Z)
    (rr sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  0 <= items < 2 ^ 32 -> 0 <= size < 2 ^ 32 -> 0 < items * size < 2 ^ 32 ->
  env c s m O sp tp lo -> lo <= bv_unsigned sp - cstack_of CMalloc -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  (forall (r : option ptr) (s' : St) (m' : mem) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
          (F' : bvmap 5 word) (fc' : bv 32),
     env c s' m' (match r with Some p => (p, items * size) :: O | None => O end) sp tp lo ->
     frame c s s' m m' sp [] -> keeps psegs (fp_of addr O) m m' -> frm0 fc' ->
     (match r with
      | None => a0' = wz 0
      | Some p =>
          a0' = wz (addr p) /\ 0 < addr p /\ addr p + items * size < 2 ^ 63 /\ addr p mod 16 = 0
          /\ wr_at psegs m' (addr p) (items * size)
          /\ (exists bs : list byte, Z.of_nat (length bs) = items * size /\ bytes_at psegs m' (addr p) bs)
          /\ Forall (fun iv => addr p + items * size <= fst iv \/ snd iv <= addr p) (fp_of addr O)
      end) ->
     implM psegs (k r) s' Q (MS (mkR rr sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                                   s10 s11 t3' t4' t5' t6') F' (ret_pc rr) fc' None m' (seg_rom psegs))) ->
  implM psegs (mbind (gmalloc gops (items * size)) k) s Q
    (MS (mkR rr sp gp tp t0 t1 t2 s0 s1 a0 (wz items) (wz size) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ZCALLOC) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros HI HS HN ENV LO SP16 FRM KC.
  eapply implM_bind; [eapply (zcalloc16 O items size HI HS HN); [exact ENV| split; reflexivity| exact LO| exact SP16| exact FRM]|].
  intros r s' ms' P.
  destruct P as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                 F' & fc' & m' & E & FC' & ENV' & FR' & KP' & R'). subst ms'.
  exact (KC r s' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' ENV' FR' KP' FC' R').
Qed.

Lemma owned_bounds : forall c s m O sp tp lo W, env c s m O sp tp lo -> owned_in addr O W ->
  Forall (fun iv => 0 < fst iv /\ snd iv <= lo) W.
Proof.
  intros c s m O sp tp lo W E OW. pose proof (L_heap _ _ _ _ _ _ _ E) as HB. pose proof (L_pos _ _ _ _ _ _ _ E) as HI.
  rewrite Forall_forall in HB, HI. unfold owned_in in OW. refine (Forall_impl _ _ OW).
  intros iv (lo' & hi' & Hin & H1 & H2). specialize (HB _ Hin). specialize (HI _ Hin). cbn in HB, HI. lia.
Qed.

(** An interval below 0x10000 or above the image, folded: [lia] does not split it. *)
Definition img_ok (A n : Z) : Prop := A + n <= 0x10000 \/ 0x60000 <= A.

Lemma owned_img : forall c s m O sp tp lo a n, env c s m O sp tp lo -> owned_in addr O [(a, a + n)] -> img_ok a n.
Proof.
  intros c s m O sp tp lo a n E OW. pose proof (L_img _ _ _ _ _ _ _ E) as HI. rewrite Forall_forall in HI.
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
  specialize (HI _ Hin). cbn in H1, H2, HI. unfold img_ok. lia.
Qed.

(** The kept intervals miss the free stack and the stream. *)
Lemma kx_disj : forall c s m O sp tp lo Kx S, env c s m O sp tp lo -> kx_off addr O sp Kx -> disj_all [(S, S + 112)] Kx ->
  disj_all [(lo, bv_unsigned sp); (S, S + 112)] Kx.
Proof.
  intros c s m O sp tp lo Kx S E KO DJ. pose proof (L_sep _ _ _ _ _ _ _ E) as SEP. rewrite Forall_forall in SEP.
  unfold disj_all, kx_off in *. rewrite Forall_forall in KO, DJ |- *. intros [a b] Hin.
  specialize (DJ _ Hin). cbn [fst snd disjoint_from] in DJ |- *. destruct DJ as [DJ _].
  split; [| split; [exact DJ| exact I]].
  destruct (KO _ Hin) as [OW|AB]; cbn [fst] in *; [| lia].
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin' & H1 & H2) _].
  cbn [fst snd] in H1, H2. specialize (SEP _ Hin'). cbn in SEP. lia.
Qed.

Ltac keepc H KP OW :=
  eapply (DEnd.cells_keep addr); [eapply (DEnd.owned_in_shrink addr); [exact OW| lia| cbn [cells_size csize zs_head dinit_priv]; lia]
                                 | exact KP| exact H].

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM psegs c s Q ms)
  | _ => idtac
  end.

Definition dinit2_R (S ni ai ti no ao to : Z) (p1 p2 : list byte) (O : list (ptr * Z))
    : (dstate ptr + Z) -> St -> mem -> word -> Prop :=
  fun r _ m' a0' =>
    match r with
    | inl d =>
        a0' = gzw Z_OK /\ d_tin d = 0 /\ d_tout d = 0
        /\ (exists p1' p2', rw_cells psegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
        /\ zrd addr dinv m' S d /\ ds_status (dd_x d) <> FINISH_STATE
        /\ ivs_disjoint (fp_of addr (dblocks d))
        /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (dblocks d))
        /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr O))
                  (fp_of addr (dblocks d))
    | inr rc =>
        a0' = gzw rc /\ rc <> Z_OK /\ in_int rc
        /\ rw_cells psegs m' S (zs_head ni ai ti no ao to p1 p2)
        /\ (exists j, rw_cells psegs m' (S + ZSTREAM_PUB) [CB 64 j])
    end.

Lemma sub_fp_of_in' : forall W W', Forall (fun iv => exists jv, In jv W' /\ fst jv <= fst iv /\ snd iv <= snd jv) W ->
  sub_fp W W'.
Proof.
  unfold sub_fp. induction W as [|[a b] W IH]; intros W' HF x Hx; cbn; [exact I|].
  apply Forall_cons_iff in HF. destruct HF as [([l h] & Hin & H1 & H2) HF]. cbn in H1, H2.
  split; [| exact (IH W' HF x Hx)]. intros Hab. apply (GzCall.outside_mem W' l h x Hin Hx). lia.
Qed.

Lemma disjoint_from_forall' : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof.
  induction W as [|[x y] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn in H1. split; [exact H1| apply IH; exact H2].
Qed.

Lemma agree_keep : forall Ok lo' hi' m1 mk mk', agree_on lo' hi' m1 mk -> owned_in addr Ok [(lo', hi')] ->
  keeps psegs (fp_of addr Ok) mk mk' -> 0 <= lo' -> hi' <= 2 ^ 64 -> agree_on lo' hi' m1 mk'.
Proof.
  intros Ok lo' hi' m1 mk mk' AG OW KP H1 H2 a Ha. destruct (AG a Ha) as [E W].
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(a' & b' & Hin & Ha' & Hb') _]. cbn [fst snd] in Ha', Hb'.
  destruct (KP (wa a)) as [E' W'].
  { rewrite wa_unsigned by lia. exact (GzCall.inside_K _ a 1 a' b' Hin ltac:(lia) ltac:(lia) a ltac:(lia)). }
  split; [congruence| intros X; apply W', W, X].
Qed.

(* ------------------------------------------------------------------------- *)
(* Between the allocations: what deflateInit2_ carries from call to call      *)
(* ------------------------------------------------------------------------- *)

Section Mid.
Variables (c : Cl) (s : St) (m m1 mzv : mem) (O : list (ptr * Z)) (lo : Z)
  (sp tp gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (S : Z) (P : ptr) (jks : list byte)
  (ni ai ti no ao to : Z) (p1 p2 jrest : list byte) (Kx : list (Z * Z)).
Hypothesis KO : kx_off addr O sp Kx.
Hypothesis DJS : disj_all [(S, S + 112)] Kx.
Hypothesis OWS : owned_in addr O [(S, S + 112)].
Hypothesis S0 : 0 < S.
Hypothesis SEPS : S + 112 <= lo \/ bv_unsigned sp <= S.
Hypothesis S63 : S + 112 < 2 ^ 63.
Hypothesis P0 : 0 < addr P.
Hypothesis PLO : addr P + 5968 <= lo.
Hypothesis PSEP : addr P + 5968 <= S \/ S + 112 <= addr P.
Hypothesis PFR : Forall (fun iv => addr P + 5968 <= fst iv \/ snd iv <= addr P) (fp_of addr O).
Hypothesis SPB : bv_unsigned sp < 2 ^ 62.
Hypothesis LOSP : lo <= bv_unsigned sp + -80.
Hypothesis LO0 : 0 <= lo.

Local Notation spi := (wz (bv_unsigned sp + -80)).
Local Notation FRC := [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Local Notation OP := ((P, 5968) :: O).

Lemma EUSPm : bv_unsigned spi = bv_unsigned sp + -80.
Proof. apply unsigned_lit. lia. Qed.

Definition carry (mk : mem) (sk : St) (Ok : list (ptr * Z)) (pW pP pH : word) (dfin : bool) : Prop :=
  env c sk mk Ok spi tp lo /\ frame c s sk m mk sp [] /\ keeps psegs Kx m mk /\ mem_inv psegs mk
  /\ stk psegs mk lo (bv_unsigned sp + -80) /\ rw_cells psegs mk (bv_unsigned sp + -80) FRC
  /\ rw_cells psegs mk (S + 48) (dinit_priv2 (addr P)) /\ rw_cells psegs mk S (zs_head ni ai ti no ao to p1 p2)
  /\ rw_cells psegs mk (S + 88) [CB 24 jrest]
  /\ rw_cells psegs mk (addr P) (dinit_A S jks 0%N cs0 pW pP pH)
  /\ rw_cells psegs mk (addr P + 5881) (if dfin then dinit_D1 jks 0%N cs0 else dinit_D0 jks 0%N cs0)
  /\ agree_on (addr P + 212) (addr P + 5881) mzv mk.

Lemma owned_OP : forall Ok, incl (fp_of addr OP) (fp_of addr Ok) ->
  owned_in addr Ok [(addr P, addr P + 5968)] /\ owned_in addr Ok [(S, S + 112)] /\ incl (fp_of addr O) (fp_of addr Ok).
Proof.
  intros Ok INC. assert (INCO : incl (fp_of addr O) (fp_of addr Ok)) by (intros x Hx; apply INC; right; exact Hx).
  split; [| split; [apply (DEnd.owned_in_incl addr O); [exact INCO| exact OWS]| exact INCO]].
  apply (DEnd.owned_in_incl addr OP); [exact INC|]. apply (DEnd.owned_in_blk addr). left. reflexivity.
Qed.

Ltac szs := cbn [cells_size csize dinit_A dsA_raw dinit_D0 dinit_D1 dsD_raw dinit_priv2 dinit_priv zs_head Nat.add]; lia.
Ltac keepc2 H KP OW :=
  eapply (DEnd.cells_keep addr); [eapply (DEnd.owned_in_shrink addr); [exact OW| lia| szs]| exact KP| exact H].

Lemma carry_call : forall mk sk Ok mk' sk' Ok' pW pP pH df,
  carry mk sk Ok pW pP pH df -> incl (fp_of addr OP) (fp_of addr Ok) ->
  env c sk' mk' Ok' spi tp lo -> frame c sk sk' mk mk' spi [] -> keeps psegs (fp_of addr Ok) mk mk' ->
  carry mk' sk' Ok' pW pP pH df.
Proof.
  ltac2:(KReplay.run1z (kr_t_DInit2Call ()) [] "#%Ykp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG'pB1!t-$8p,2Stg002]S19g003=S1:p,3ptrg003]S1;O2S1<O1S1=Q!sV&Q1=Q17!s%%g004;S1>g004[S1?f9f8f7f3f2f1f0O7g006SS1@p,3envp,1cf9f:f8g006nQ16g007TS1Ag0081S1BQ16p,2spO2S1Cg008[!uf299S1D!s4$!ul$S1EO1S1F!s2%GO1S1HO1S1IO2S1JO2S1Kp,2tpp,2loO7Q1@p,5framep,1cp,1sf9p,1mf:!tE$g009^S1LQ1:Q1;Q!ut%MO1S1N!sc$g00:>S1Og00;_S1Pp,2Kx!sf%O4!sF%=;S1QQ1Pf:O2!s8%>WS1R!s8$!tT$Q1J!sR'@1S1S!s@$Q1Jg00AOS1Tg00AoS1Ug00CLS1Vp,2s8O1Q1TQ1UQ!s6%7!s626!s625!s624!s623!s622!s621!s620!s61raO1Q1LQ1UO1O3!s$5S1W!uY$Q!uT+Ap,1Sg00DiS1X!{+1D!x9+Y!s,%Z!s,%[O2S1\g00EGp,4addrp,1P!sB%]!t,0!t&&Fkp,2nip,2aip,2tip,2nop,2aop,2top,2p1p,2p2O8S1^!tp7Q!tk0DQ!yt%_O1S1`!|j'aO2S1b!v,%g00HHg00IeS1cQ!s%gg00JDS1d!t:%eO1S1f!tH%!s$GS1gp,5jrestO2!wh,S1h!vO2!vn-g00JcS1ip,1Sp,3jksg00LCS1jg00LaS1kf4f3f2O7!vP5!sm-!vY$D!vY-!s%/`!ty7lO2S1mQ1>Q19!tw$f1g00N?!tS%Q1jQ1kO3S1ng00O`!s<3oi204dfinn01120000!s'$S1pO4g00QAS1q!tr8!to+!s+%Y!tc1rO2S1sQ1mp,3mzvf:O4O2!s$5g00R`S1tQ1Mg00S9S1u!#65$!t>&!y5$<g00TTS1v!sA%Q1;p,1PQ!{g6!s+/_!vJ5O1S1wO4p,1O!|m%xQ!t>2f9O3O3!#6d,8f9f7Q!#5T0!#5Q-f<f9f=f:Q1KQ!#53$OQ1P!s}4<O3f>f;O4Q1?f<f;f:!#80%6O7!#9<$!s+5f0!tV-;f<!t3$!#7+B<p,1mf=p,2sp!t_&@!tb%!#6b+=!z?&QQ1Pf=O2!s3$R!s3$!#6X/!za&=Q1JQ!#480=Q1\Q!#3D0=!~V%^!sM2bQ!|B1=!y_2!|=-!zR%f7f6f5!|31=Q!{F14Q1nQ1o!zp1O4Q1qQ!z2/=!z29!vU7=!v7$>!vU@>!vU/>!vU/>!vU7>!vU5>!vU5>!vU6>!vU5>!vUD!yc&!sn2!vU05!vUI>!vU7Q!}Z$Q!|@6=!|@2<f=f;!|@?@f=fAf>!|@B@O3fBf?O!|@$@f?f>f=!|H%!|@A!xG2?!x%$@!xG@A!xG/A!xG/A!xG7A!xG5A!xG5A!xG6A!xG5A!xGD;f:f9!xG1A!xG28!xGIA!xG9!v-4B!v-/B!v-/B!v-7B!v-5B!v-5B!v-6B!v-5B!v-D!xr&!sn2!v-09!v-IB!v-5!{M=A!{M2@fAf?!{M?DfAfEfB!{MBDO3fFfCO!{M$DfCfBfA!{U%!{M?!wx3D!wx/E!wx/E!wx7E!wx5E!wx5E!wx6E!wx5E!wxD!}r$!wx1E!wx2<!wxIE!wx7!un'F!un/F!un7F!un5F!un5F!un6F!un5F!unD!x5&!sn2!un0=!unIF!un3!zf=E!zf2DfEfC!zf?HfEfIfF!zfBHO3fJfG!zf%HfGfFfE!zn%!zfA!w`$H!w`/I!w`7I!w`5I!w`5I!w`6I!w`5I!w`D!|u$!w`1I!w`2@!w`II!w`5!u_'J!u_7J!u_5J!u_5J!u_6J!u_5J!u_D!wh&!sn2!u_0A!u_IJ!u_1!z?=I!z?2HfIfG!z??LfIfMfJ!z?BLO3fNfK!z?%LfKfJfI!zG%!z?A!wQ$L!wQ7M!wQ5M!wQ5M!wQ6M!wQ5M!wQD!|A$!wQ1M!wQ2D!wQIM!wQ3!sv'N!uH5N!uH5N!uH6N!uH5N!uHD!wD&!sn2!uH0E!uHIN!uH/!yq=M!yq2LfMfK!yq?PfMfQfN!yqBPO3fRfO!yq%PfOfNfM!yy%!yqA!uh$P!w:5Q!w:5Q!w:6Q!w:5Q!w:D!{^$!w:1Q!w:2H!w:IQ!w:1!st'R!u35R!u36R!u35R!u3D!vr&!sn2!u30I!u3IR!u3,!yE=Q!yE2PfQfO!yE?TfQfUfR!yEBTO3fVfS!yE%TfSfRfQ!yM%!yEFT!v}5U!v}6U!v}5U!v}D!zw$!v}1U!v}2L!v}IU!v}/!sr'V!tv6V!tv5V!tvD!vJ&!sn2!tv0M!tvIV!tv'!xs=U!xs2TfUfS!xs?XfUfYfV!xsBXO3fZf!~U$?fXfWfVfU!x{%!xsFX!vh6Y!vh5Y!vhD!z:$!vh1Y!vh2P!vhIY!vh,!sp'Z!t`5Z!t`D!uy&!s[0!t`2Q!t`IZ!t`%!xH=Y!xH2XfYfW!xH?\fYf]fZ!xHB\O3f^f[!xH%\f[fZfY!xP%!xHF\!vR5]!vRD!yS$!vR1]!vR2T!vRI]!vR'!sn'^!tKD!uP&!tK/^!tK2U!tKI^O4!wu?]!wu2\f]f[!wu?`f]faf^!wuB`O3fbf_!wu%`f_f^f]!w}%!wuF`!v=D!xk$!v=1a!v=2X!v=Ia!v=%!sl'b!sl2Y!slIbO4!w%=a!w%2`faf_!w%?dfafefb!w%BdO3S1yfffc!w+%dfcfbfa!w4%!w+Fd!ua2[!uaIe!ua0y!uP0cfd!u,$!uP<gfdfhfe!uPBgO3fiffO4g00U4fhf3!wi$g00VoS1z!sS1hQ1T!t\$v!#zr$!yR2!#`X2wO2S1{O4Q1NO3S1|!yY&!s{D1S!#vC7!#rk'!#x3%}!#o;-~O2S20!t:'21!vX,!ug1!#o`$S22!v$4hO3O3!#3B'!ts2iQ!u5;iQ!t;-!s}6i!s}%Q1?fifhfgfffefdfcO7f0!ss4k!t5<l!t5Bl!t5'!sa5m!saBmO3O3Q1?fmflfkfj!tv%!tn8o!sqBpO3O3g00XSS2!zk/ofpfn!#qrEop,1mfp!#hz+S2!v+%!#`{0pO4S25!s?$QQ1PfpO2S26!s6$R!s6$!#RK+S27!#3x+p!#Kp&S28!s<0!#Eg$S29!s<-!#@0'S2:!sS0!#:}$S2;!sS0!{`0!#6D4!vz$O7S2<O4S2=!sw0!~y0j!~y9S2>!~|3!u|$?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2f;Q23Q24Q2Hp,7L_trans!wF+r!wH&s!wJ,fbp,6L_mono!x9$rfo!sE-KQ1NQ1Lg00XnS2IO1f:g00ZHS2J!~+$JQ1;g00ZfS2Kf0Q1CO2i211zpB0121g00[BS2L!~F'!~7%2M!#~@&!s%%!~F$S2N!s,%OO2S2Pg00[jS2Qg00\FS2RQ2MO2S2SQ2KQ2RQ2OO2Q2QQ2Rg00\dS2TQ2M!s<$S2UO2!#7D$S2V!s/'W!s^'!sl$Xg00]AS2Yg00]]S2Z!sc%f1O3pB0000i222Ha!u:$2S2[Q2XQ2Y!si'!t-+pB1!sF$\Q2LQ!uK&2Q2NO1S2]O1S2^O2S2_Q!u+,^!u+'Q!u#&!sH$`!u#,a!s/'b!tB'!tj%^!tj,!td'c!td1`!td3df1g00^AS2eg00^[g00_A!uz'O2Q2SeS2fO1S2gQ2af4Q!s3%hQ2V!xH$Lg00_bS2iO1Q19Q2iO1g00`NS2jQ1;f1O2S2kg00`lS2lQ1;!sE$aJS2mg00anS2n!s;'bYS2og00c8S2pQ2pg00cXS2qg00d8S2r!yY%dcS2s!s1%eFS2t!tS$3O2S2ug00eiS2!#96$IO2S2wO3S2xg00fLS2yQ2uO4g00g3S2zO7g00gSQ!tN&Q2qO2S2{g00h5f0f2Q2eQ1>g00hgS2|O2g00iG!s8%iaf0f!v:$|O3dg00jMQ1;Q2Rf1O3O4S2}i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!wz$6!sr$KQ1Af0!u=&~f0!w}$126!|K%1i277__arith!si$7i287__sat67!s7$8i29!s7&5!s7$9i2:!s7&4!s7$:!s=';!s=&6!s7$;!se%Q1BQ16Q1KO2S30g00jlS31O6!w@%ldQ1LQ!~F$0O2f0i2<1H!u4$<i2=1x!s1$=O<O!#3l$5Q2Gg00nB!#7d/sfpf^g00oe!#=03Q1C!sN$!#3h%KOg011D!#@F6qO3Q22!sr$9f0O7Q17!v[$C!u7%f0O2S32O2p,7L_abov!#AK$tfqfufr!#4g$f1f<Q!#4W,Q!#4R$!sf$2O2O2!#4T$S33Q2PQ2WQ2[Q2\Q2_Q2bQ2cQ2dQ!|'$Q!{|,;!v>$!{z012fS34!t,$!|$$2O2S35f1g013DS36!zE$O4S37Q!|7+13bS38!zb,oQ!|$$Q2qQ2m!s=9r!t0$uQ2yQ!|'&!#6O%2S39O4Q!{`%14FS3:Q2pO1!spBxQ2yQ!s`+S3;O8Q2{Q2}!{B%!{6%!{,%!z}%i2>4__x!vS%>!v+&2Kf0f1O2!{?&1!{?$!uy%<!#4>,6!s+$>!wD+8O2Q1Cf7O!t6%!{A&!zw%!{'/!zx030Q31O6g014hS3=O;i2?2H!zR%?!zX&:O7!zX$6Q2Fp,4L_mi!#@/9f!ug$3Q27Q2Ep,5L_stk!sR?!#?a/30O4g015DQ1;Q30!v+$!sF$r!sW%0O4!ys%f0Q1J!u-$!sG&q!#@J+f0i2@1X!uU$@!s+%!t`$8Q2Dg015`Q1Pfs!#@d&fRQ17Q1@!w1$JQ32!#9C$32Q1AQ1Jg017FS3>g017fS3?Q1WO1O1S3@!#XD$!|7M33g019G!t9,!wz%!z$$AO2S3B!tF$A!tF%Q3>!$?cU!s%~!s%?gO1!s$AS3C!s95DO1!s$aS3EO1S3FO2S3GO2S3!#x}%!vh21XQ1HO1S3IO2S3JO!|U$Kg019nQ3BQ3H!sW4;f!#>N$=Q3IO1S3LO2S3MO2g01:WS3NQ3BO1g01;5S3O!}i'Q!s^/!s4$!{'$NQ2Qf1f0O2O1i2A1y!sH$A!t-'AQ3AQ2e!sQ$AO2Q3GQ3Mg01;ZS3P!#5r&!s%/A!t5/!s1:A!tb'eQ1;g01<@!s7%g01<cQ1A!t^&4O2i2B1m!s]$Bi2C1n!s1$CS3Q!u~$J!th&1JO2Q3FQ3Lg01=GS3Rg01=lS3S!tg,3>!zq$!t_83S!uY'>f0O1!#8p%=S3TQ3EQ3I!sD'IO2O<OBO<O6f0O4Q3K!#98Fp-0!tU'!#9;0Q!#8j+Q!#8e8g01>K!#7u73;g01>o!sB7f4O6O7Q!#8^&!#81D!s+$>i2D4__p!#@D$D!u'-!~n$2~f1!#81$Q!#816!s+$Df0!yo$BQ16f9O2S3UQ3!wa$U!#8E$4!#8ELi2E3Hx0!s3$E!#8R&Q3=O;!tn$!#8G%g01?S!#6&&3@O4e!#8W%9Q2Cg01A3S3V!#?H1!#O}$fsfpg01BSS3W!sG2p,1SQ20!sN$AQ1\!yQ$?Q1]!~4$2S3Xf1!#>xK!x`22k!x`+!#>0Fs!s2'!#G'$[O2O3S3Y!#=T%!xDAQ!#A0'Af0!sb$S3Z!#EN+p,1SO1!wWMg01D8S3[!#>1$!v5'CO1S3\O2S3]Q20!#>O&!vY$XQ1GO1S3^O2S3_!sD%!#4<+K!#4</K!}['NQ2K!#4<&!sC$!#47%S3`Q3]Q3_Q!#3|^3!#z_$\!#3=&\O2Q3\Q3^Q3RQ!#33KTQ3CQ3^!~s'^!~s%Q20!s%$!s;$20O2S3aO<!y>~!y>%!y8$3Y!y8&!t[$3!yQ7~!yQ%b!yQN!vP$Z!sz$!yZ&~O2S3c!yZ]O4Q2KQ3X!v>$eO:f9fNO:!}g$:Q2BQ!}b4!#ZK%!~@$!}^;!#b7-!}`&^!}`'d!}`~!}`1u!vwHS3!y5%Kf0!#Oj+S3f!viUQ!}@'!un+DO1S3gO2S3h!}A,\!}-C3`Q3h!~+$!|f`!#^W$1!#<6%!uC$2Q3gQ1[!|iSDQ1[!}V'[!|i0!|^~!|^+3YQ2yQ!|5Q3ZQ!{{fd!{{-J!{{&;Q2A!{{5!#c1$!{z@!sI$AQ1b!{x'h!{x'i!#:Z~!#:Z>a!#4/$j!#:ZVaO2S3k!w%]!|;+!v0&1gO1S3lO2S3m!#:U/bQ1XQ1ZO1S3nO2S3o!|MGmQ3o!#:5cbQ1b!{]'bO2Q3lQ3n!|JR1gQ3n!#:5&n!|J~!|J9!#:&%j!#:&&n!#:&&!#9lTk!sd$!|egi!|e-F!|e&=Q2@!#9b6!#lZ-2<!|o;!#m$/{!s62!#v&1!}4%2<!}4'pf5!wLH3eQ!#8c$!ss-O1S3q!uvM!#8o,!t`21c!s%~!s%~!s%~!s%~!s%A3E!#V12rO1!s$~!s$~!s$eS3sO1S3tO2S3uQ1{!#7>%s!s1%!#7'@uQ1s!#@Rc!|7-!~l2e!$%M2O2Q3tQ1r!#@mRsQ1r!#86&r!#7I%1{Q1{!s;'{O2S3v!#7T~!#7T-!#=6+r!#=6$w!#=R6w!sB%x!#7mPf0!s|$S3y!s3&wO2S3z!#7y&Q!#4|N!#7t%p!v>$!#7t$B!#7t%>Q2?Q1>!#|f%t!#|f10!$0a:!sT$r!sT$pO4i2F3GDk!th$Ffj!sE&s!sE$nO4!#8|3!s_%nftfq!#8r3r!#8r2!sR$AQ1m!#Bl&n!{V$2S3{f6!#Bl~!#Bl<l!x@%|!#BlVlO2S3}!x5XS3~!#Bj,!v-%rO1S40O2S41!~R,!$l7$!#~m-F!#3+'42O2S43!~tF41Q43!#BycmQ1m!}T'mO2Q40Q42!~VSrQ4!#yz$;Q42!~V0!~K~!~K23|!xm&!tP$!#By$!~2RQ3}!sd$Q!}~\S4!~%%{!~%+:f0O:!t6$F!}-0o!}-<o!}-Zo!}-&45f6Q3~Q!tY%45!tY7i2G1bn0112G01020101f>O1g01Dcf!$1$0sfpf=!#DYD!sZ%!#D0I!~Pd3w!~:Q3y!x?X!#T?~!zr'!zeS3}!z]\:f9!uHf!#}zW!}P$2RO2S46g01F\S47!#\F,!#}uG46!xi0!#lgB!t@$QQ2Rf!#Rb%2R!#}e%r!$%^$!#lU+!#KS1p,2P0O2!vxM!vt=!$5['5O1S48O2!$5P+!s4%!$5P,48O2S49!ti'S4:!s/%!$5M/48!$5M2!$5J/!se,!uP$2Q2gQ4:!xF$af7Q2fO1!$'},;Q1TQ2ig01GCg01GoS4;!#tX$HXS4<!sG$fO2Q!s<$Q!s7&e!s73cQ1dO1O2!s6'dO2O3!$AK$1IAO2!yc'O3!#rz+4!{e$!s+%!$+|$f3!$,B%3O2O4f!sJ+5f3!sI'O4O4!zEa!$,;$EO2S4=!#>x,!s=%YO2S4>Q2wO3!zV3!t;W4>Q47g01ImS4?Q!{k,MO2S4@Q11Q2]O1!t:i3xQ2yQ4=!|^P!#4+$!tj%4@Q16!tZ+O8O8!#vVJH4__x3!s4$HQ!yn+2Kf1Q1Af2Q1I!$<I$Qf3Q2`!$/|'2Q1wO2f3!s7+3Q1lO2!{#1!s+/!#w40Hf0!$66$lo!#LH2LOSPp,3SPBp,3PLOO!$8:$7i2I!$8K%!}r%I!~8Gi2J!s[&!sO%J!sa%O;O4!s$7Q1?fpfofn!$Jv&O7ei2K4INCO!vA$Ki2L4OWS'!s4$L!#rl$n20010!s#$12!s/&!sF$<i2M3OWP!s3$M!sS=i2N1a!th$Ni2O3KP!t,%Oi2P3FR!s3%Pi2Q4ENV!s4%Qi2R3INC!s3$Ri2S3AGk!s3$S!s+$F!t;21!th5T3GA!sY%T!sS+1!sS;U3ZR!sS%U!sS'1!sS<V3ZH!sS%V!t$EW3ZS!sS%W!sSEX4FRC!sT%X!tVEY4STK!sT%Y!t&EZ3MI!sS%Z!sSE[3KX!sS%[!sSE\3F!v[&\!sSE]4ENV!sT%]!sTE^2df!s2$^i2_2p!$@f$_i2`2p!z4%`i2a2pW!s2$ai2b3Ok!yX%bi2c3s!s3&ci2d3m!s3&di2e2O!tQ%ei2f2s!s2%fi2g2m!s2%go").
Qed.

(** a write confined to [W] misses the kept intervals *)
Definition seg_ok (W : list (Z * Z)) : Prop :=
  Forall (fun iv => (S + 48 <= fst iv /\ snd iv <= S + 88) \/ (addr P <= fst iv /\ snd iv <= addr P + 212)
                    \/ (addr P + 5881 <= fst iv /\ snd iv <= addr P + 5968)) W.

Lemma seg_sub : forall W Ok, seg_ok W -> incl (fp_of addr OP) (fp_of addr Ok) ->
  sub_fp W ((lo, bv_unsigned spi) :: fp_of addr Ok).
Proof.
  intros W Ok SW INC. destruct (owned_OP Ok INC) as (OWP & OWS' & _).
  unfold owned_in in OWP, OWS'. apply Forall_cons_iff in OWP, OWS'.
  destruct OWP as [(a1 & b1 & H1 & A1 & B1) _]. destruct OWS' as [(a2 & b2 & H2 & A2 & B2) _]. cbn [fst snd] in *.
  apply sub_fp_of_in'. refine (Forall_impl _ _ SW). intros [x y] [Hs|[Hp|Hp]]; cbn [fst snd] in *.
  - exists (a2, b2). split; [right; exact H2| cbn; lia].
  - exists (a1, b1). split; [right; exact H1| cbn; lia].
  - exists (a1, b1). split; [right; exact H1| cbn; lia].
Qed.

Lemma seg_disj : forall W, seg_ok W -> disj_all W Kx.
Proof.
  intros W SW. unfold disj_all, kx_off in *. rewrite Forall_forall in KO, DJS |- *. intros [a b] Hin.
  specialize (DJS _ Hin). cbn [fst snd disjoint_from] in DJS. destruct DJS as [DS _].
  apply disjoint_from_forall'. refine (Forall_impl _ _ SW). intros [x y] Hxy. cbn [fst snd] in *.
  destruct (KO _ Hin) as [OW|AB]; cbn [fst] in *.
  - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(a' & b' & Hin' & H1 & H2) _]. cbn [fst snd] in H1, H2.
    rewrite Forall_forall in PFR. specialize (PFR _ Hin'). cbn [fst snd] in PFR. lia.
  - lia.
Qed.

Lemma carry_seg : forall mk sk Ok mk' pW pP pH (df : bool) pW' pP' pH' (df' : bool) W,
  carry mk sk Ok pW pP pH df -> incl (fp_of addr OP) (fp_of addr Ok) -> seg_ok W ->
  munch W mk mk' -> wmono psegs mk mk' -> mem_inv psegs mk' ->
  stk psegs mk' lo (bv_unsigned sp + -80) -> rw_cells psegs mk' (bv_unsigned sp + -80) FRC ->
  rw_cells psegs mk' (S + 48) (dinit_priv2 (addr P)) -> rw_cells psegs mk' (addr P) (dinit_A S jks 0%N cs0 pW' pP' pH') ->
  rw_cells psegs mk' (addr P + 5881) (if df' then dinit_D1 jks 0%N cs0 else dinit_D0 jks 0%N cs0) ->
  carry mk' sk Ok pW' pP' pH' df'.
Proof.
  intros mk sk Ok mk' pW pP pH df pW' pP' pH' df' W (ENVk & FRk & KXk & MIk & STKk & FRCk & ZSk & ZHk & ZRk & GAk & GDk & AGk)
         INC SW MU WM MI' STK' FRC' ZS' GA' GD'.
  assert (MUO : munch ((lo, bv_unsigned spi) :: fp_of addr Ok) mk mk')
    by (eapply munch_weaken; [| exact MU]; exact (seg_sub W Ok SW INC)).
  destruct (L_own _ _ _ _ _ _ _ _ ENVk MUO WM MI') as [ENV' FR'].
  unfold carry. split; [exact ENV'|].
  split; [eapply L_trans; [exact FRk|]; exact (L_mono _ _ _ _ _ sp _ [] [] FR' ltac:(rewrite EUSPm; lia) (fun x H => H))|].
  split; [eapply GzCall.keeps_trans; [exact KXk| exact (GzCall.disj_all_keeps psegs W Kx mk mk' MU WM (seg_disj W SW))]|].
  split; [exact MI'|]. split; [exact STK'|]. split; [exact FRC'|]. split; [exact ZS'|].
  assert (DW : forall A n, (A + n <= S + 48 \/ S + 88 <= A) -> (A + n <= addr P \/ addr P + 5968 <= A) -> disjoint_from W A n).
  { intros A n H1 H2. apply disjoint_from_forall'. refine (Forall_impl _ _ SW). intros [x y] Hxy. cbn [fst snd] in *. lia. }
  split; [eapply rw_cells_transport; [exact ZHk| exact MU| exact WM| apply DW; szs]|].
  split; [eapply rw_cells_transport; [exact ZRk| exact MU| exact WM| apply DW; szs]|].
  split; [exact GA'|]. split; [exact GD'|].
  intros a Ha. destruct (AGk a Ha) as [E W1].
  assert (AW : agree_on (addr P + 212) (addr P + 212 + 5669) mk mk').
  { apply (agree_on_of_munch W mk mk' _ _ MU WM); [lia| lia|]. apply disjoint_from_forall'. refine (Forall_impl _ _ SW).
    intros [x y] Hxy. cbn [fst snd] in *. lia. }
  destruct (AW a ltac:(lia)) as [E' W']. split; [congruence| intros X; apply W', W1, X].
Qed.

(** 1.4: the first segment also holds deflateInit2_'s memset over the state block (P + 8 .. P + 5968) *)
Definition seg_ok0 (W : list (Z * Z)) : Prop :=
  Forall (fun iv => (S + 48 <= fst iv /\ snd iv <= S + 88) \/ (addr P <= fst iv /\ snd iv <= addr P + 5968)) W.

Lemma seg_sub0 : forall W Ok, seg_ok0 W -> incl (fp_of addr OP) (fp_of addr Ok) ->
  sub_fp W ((lo, bv_unsigned spi) :: fp_of addr Ok).
Proof.
  intros W Ok SW INC. destruct (owned_OP Ok INC) as (OWP & OWS' & _).
  unfold owned_in in OWP, OWS'. apply Forall_cons_iff in OWP, OWS'.
  destruct OWP as [(a1 & b1 & H1 & A1 & B1) _]. destruct OWS' as [(a2 & b2 & H2 & A2 & B2) _]. cbn [fst snd] in *.
  apply sub_fp_of_in'. refine (Forall_impl _ _ SW). intros [x y] [Hs|Hp]; cbn [fst snd] in *.
  - exists (a2, b2). split; [right; exact H2| cbn; lia].
  - exists (a1, b1). split; [right; exact H1| cbn; lia].
Qed.

Lemma seg_disj0 : forall W, seg_ok0 W -> disj_all W Kx.
Proof.
  intros W SW. unfold disj_all, kx_off in *. rewrite Forall_forall in KO, DJS |- *. intros [a b] Hin.
  specialize (DJS _ Hin). cbn [fst snd disjoint_from] in DJS. destruct DJS as [DS _].
  apply disjoint_from_forall'. refine (Forall_impl _ _ SW). intros [x y] Hxy. cbn [fst snd] in *.
  destruct (KO _ Hin) as [OW|AB]; cbn [fst] in *.
  - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(a' & b' & Hin' & H1 & H2) _]. cbn [fst snd] in H1, H2.
    rewrite Forall_forall in PFR. specialize (PFR _ Hin'). cbn [fst snd] in PFR. lia.
  - lia.
Qed.

(** the first carry: the state's header written (dinit2_state) after its allocation *)
Lemma carry_init : forall sk mk' W,
  env c sk m1 OP spi tp lo -> frame c s sk m m1 sp [] -> keeps psegs Kx m m1 ->
  rw_cells psegs m1 S (zs_head ni ai ti no ao to p1 p2) -> rw_cells psegs m1 (S + 88) [CB 24 jrest] ->
  seg_ok0 W -> munch W m1 mk' -> wmono psegs m1 mk' -> mem_inv psegs mk' ->
  stk psegs mk' lo (bv_unsigned sp + -80) -> rw_cells psegs mk' (bv_unsigned sp + -80) FRC ->
  rw_cells psegs mk' (S + 48) (dinit_priv2 (addr P)) ->
  rw_cells psegs mk' (addr P) (dinit_A S jks 0%N cs0 (jw jks 96) (jw jks 112) (jw jks 120)) ->
  rw_cells psegs mk' (addr P + 5881) (dinit_D0 jks 0%N cs0) ->
  agree_on (addr P + 212) (addr P + 5881) mzv mk' ->
  carry mk' sk OP (jw jks 96) (jw jks 112) (jw jks 120) false.
Proof.
  intros sk mk' W ENVk FRk KXk ZHk ZRk SW MU WM MI' STK' FRC' ZS' GA' GD' AGz.
  assert (INC : incl (fp_of addr OP) (fp_of addr OP)) by apply incl_refl.
  assert (MUO : munch ((lo, bv_unsigned spi) :: fp_of addr OP) m1 mk')
    by (eapply munch_weaken; [| exact MU]; exact (seg_sub0 W OP SW INC)).
  destruct (L_own _ _ _ _ _ _ _ _ ENVk MUO WM MI') as [ENV' FR'].
  unfold carry. split; [exact ENV'|].
  split; [eapply L_trans; [exact FRk|]; exact (L_mono _ _ _ _ _ sp _ [] [] FR' ltac:(rewrite EUSPm; lia) (fun x H => H))|].
  split; [eapply GzCall.keeps_trans; [exact KXk| exact (GzCall.disj_all_keeps psegs W Kx m1 mk' MU WM (seg_disj0 W SW))]|].
  split; [exact MI'|]. split; [exact STK'|]. split; [exact FRC'|]. split; [exact ZS'|].
  assert (DW : forall A n, (A + n <= S + 48 \/ S + 88 <= A) -> (A + n <= addr P \/ addr P + 5968 <= A) -> disjoint_from W A n).
  { intros A n H1 H2. apply disjoint_from_forall'. refine (Forall_impl _ _ SW). intros [x y] Hxy. cbn [fst snd] in *. lia. }
  split; [eapply rw_cells_transport; [exact ZHk| exact MU| exact WM| apply DW; szs]|].
  split; [eapply rw_cells_transport; [exact ZRk| exact MU| exact WM| apply DW; szs]|].
  split; [exact GA'|]. split; [exact GD'|].
  exact AGz.
Qed.

(** a block's own facts, and its cells (which every carry step keeps) *)
Definition bfresh (r : option ptr) (Ob : list (ptr * Z)) : Prop :=
  match r with
  | None => True
  | Some p => 0 < addr p /\ img_ok (addr p) 65536 /\ addr p + 65536 <= lo /\ addr p mod 16 = 0
              /\ Forall (fun iv => addr p + 65536 <= fst iv \/ snd iv <= addr p) (fp_of addr Ob)
  end.
Definition bcells (mk : mem) (r : option ptr) (jk : list byte) : Prop :=
  match r with None => True | Some p => rw_cells psegs mk (addr p) [CB (Z.to_nat 65536) jk] end.

Lemma bcells_call : forall mk mk' r jk Ok, bcells mk r jk -> incl (fp_of addr (oblk r 65536)) (fp_of addr Ok) ->
  keeps psegs (fp_of addr Ok) mk mk' -> bcells mk' r jk.
Proof.
  intros mk mk' [p|] jk Ok B INC KP; [| exact I]. cbn [bcells] in *.
  eapply (DEnd.cells_keep addr); [| exact KP| exact B].
  apply (DEnd.owned_in_incl addr [(p, 65536)]); [exact INC|].
  cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. apply (DEnd.owned_in_blk addr). left. reflexivity.
Qed.

Lemma bcells_seg : forall mk mk' r jk Ob W, bcells mk r jk -> bfresh r Ob -> incl (fp_of addr OP) (fp_of addr Ob) ->
  seg_ok W -> munch W mk mk' -> wmono psegs mk mk' -> bcells mk' r jk.
Proof.
  intros mk mk' [p|] jk Ob W B BF INC SW MU WM; [| exact I]. cbn [bcells bfresh] in *.
  destruct BF as (B0 & B1 & B2 & B3 & B4). destruct (owned_OP Ob INC) as (OWP & OWS' & _).
  unfold owned_in in OWP, OWS'. apply Forall_cons_iff in OWP, OWS'.
  destruct OWP as [(a1 & b1 & H1 & A1 & C1) _]. destruct OWS' as [(a2 & b2 & H2 & A2 & C2) _]. cbn [fst snd] in *.
  rewrite Forall_forall in B4. pose proof (B4 _ H1) as F1. pose proof (B4 _ H2) as F2. cbn [fst snd] in F1, F2.
  eapply rw_cells_transport; [exact B| exact MU| exact WM|]. apply disjoint_from_forall'. refine (Forall_impl _ _ SW).
  intros [x y] Hxy. cbn [fst snd cells_size csize] in *. rewrite Nat.add_0_r, Z2Nat.id by lia. lia.
Qed.

End Mid.

(** a 64 KiB allocation's result, NULL or not, in one form *)
Lemma rb_facts : forall (r : option ptr) (a0 : word) (m' : mem) (Ob : list (ptr * Z)) (lo' : Z) (c : Cl) (s' : St) (sp' tp' : word),
  env c s' m' (match r with Some p => (p, 65536) :: Ob | None => Ob end) sp' tp' lo' ->
  (match r with
   | None => a0 = wz 0
   | Some p =>
       a0 = wz (addr p) /\ 0 < addr p /\ addr p + 65536 < 2 ^ 63 /\ addr p mod 16 = 0 /\ wr_at psegs m' (addr p) 65536
       /\ (exists bs : list byte, Z.of_nat (length bs) = 65536 /\ bytes_at psegs m' (addr p) bs)
       /\ Forall (fun iv => addr p + 65536 <= fst iv \/ snd iv <= addr p) (fp_of addr Ob)
   end) ->
  a0 = wz (oadr addr r) /\ bfresh lo' r Ob
  /\ (match r with
      | None => True
      | Some p => wr_at psegs m' (addr p) 65536
                  /\ exists bs : list byte, Z.of_nat (length bs) = 65536 /\ bytes_at psegs m' (addr p) bs
      end).
Proof.
  intros [p|] a0 m' Ob lo' c s' sp' tp' E H.
  - destruct H as (EA & P0 & P63 & PAL & PWR & BY & PFR).
    pose proof (L_heap _ _ _ _ _ _ _ E) as HB. pose proof (L_img _ _ _ _ _ _ _ E) as HI.
    unfold fp_of in HB, HI. cbn [map fst snd] in HB, HI. apply Forall_cons_iff in HB, HI.
    destruct HB as [B1 _]. destruct HI as [I1 _]. cbn [fst snd] in B1, I1.
    split; [exact EA|]. split; [cbn [bfresh]; split; [exact P0| split; [exact I1|]]; repeat split; [lia| exact PAL| exact PFR]|].
    split; [exact PWR| exact BY].
  - split; [exact H|]. split; exact I.
Qed.

(** a block's bytes as one cell run *)
Lemma bcells_of : forall (r : option ptr) (m' : mem) (jw : list Z),
  (match r with None => True | Some p => wr_at psegs m' (addr p) 65536 end) ->
  (match r with None => jw = [] | Some p => zlen jw = 65536 /\ bytes_at psegs m' (addr p) (gz_bytes jw) end) ->
  bcells m' r (gz_bytes jw).
Proof.
  intros [p|] m' jw W J; [| exact I]. destruct J as [L B]. cbn [bcells]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [| exact I]. unfold gz_bytes. rewrite length_map. unfold zlen in L.
    apply Nat2Z.inj. rewrite Z2Nat.id by lia. exact L.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
  - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact W.
Qed.

Lemma dinit2_call : forall (O : list (ptr * Z)) (S ni ai ti no ao to level strategy V : Z) (p1 p2 : list byte)
    (jmsg jstate : word) (jrest : list byte) (Kx : list (Z * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  in_int level -> in_int strategy -> disj_all [(S, S + 112)] Kx -> owned_in addr O [(S, S + 112)] ->
  0 < V -> V + 1 <= 0x60000 -> S mod 8 = 0 ->
  env c s m O sp tp lo ->
  rw_cells psegs m S (zs_head ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  cstr psegs m V zlib_version14 -> kx_off addr O sp Kx ->
  lo <= bv_unsigned sp - 80 - cstack_of CMalloc -> lo <= bv_unsigned sp - 112 - cstack_of CFree ->
  0 <= cstack_of CMalloc -> 0 <= cstack_of CFree -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM psegs (gd_init2_of (gmalloc gops) (gfree gops) (gfresh gops) level strategy) s
    (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] Kx
       (fun r => match r with inl d => O ++ dblocks d | inr _ => O end) (dinit2_R S ni ai ti no ao to p1 p2 O))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw level) (wz 8) (wz 31) (wz 8) (gzw strategy) (wz V) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_DINIT2) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros RL RSG DJS OWS HV0 HVI SAL ENV ZP CV KO LOM LOF HCM HCF SP16 FRM.
  unfold in_int in RL, RSG.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB. pose proof (L_relro _ _ _ _ _ _ _ ENV) as RC.
  pose proof (owned_bounds _ _ _ _ _ _ _ _ ENV OWS) as BS. apply Forall_cons_iff in BS. destruct BS as [(BS1 & BS2) _].
  cbn [fst snd] in BS1, BS2.
  pose proof (owned_img _ _ _ _ _ _ _ S 112 ENV OWS) as SIMG. pose proof (L_loimg _ _ _ _ _ _ _ ENV) as LOI.
  assert (SEPS : S + 112 <= lo \/ bv_unsigned sp <= S).
  { pose proof (L_sep _ _ _ _ _ _ _ ENV) as SEP. rewrite Forall_forall in SEP.
    unfold owned_in in OWS. apply Forall_cons_iff in OWS. destruct OWS as [(lo' & hi' & Hin & H1 & H2) _]. cbn in H1, H2.
    specialize (SEP _ Hin). cbn in SEP. lia. }
  (* the stream's cells and the version's first byte *)
  assert (ZH : rw_cells psegs m S (zs_head ni ai ti no ao to p1 p2)) by exact (GzCall.rw_cells_prefix psegs _ _ _ _ ZP).
  assert (ZS : rw_cells psegs m (S + 48) [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0)])
    by exact (rw_cells_mid _ _ _ 8 5 (S + 48) ZP ltac:(cbn; lia)).
  assert (ZR : rw_cells psegs m (S + 88) [CB 24 jrest]) by exact (rw_cells_mid _ _ _ 13 1 (S + 88) ZP ltac:(cbn; lia)).
  clear ZP.
  assert (VER : bytes_at psegs m V [Z_to_bv 8 49]).
  { destruct CV as [CB _]. change (gz_bytes (zlib_version14 ++ [0])) with ([Z_to_bv 8 49] ++ gz_bytes [46; 52; 0]) in CB.
    apply bytes_at_app in CB. exact (proj1 CB). }
  pose proof (kx_disj _ _ _ _ _ _ _ _ S ENV KO DJS) as DJK.
  assert (OWS' := OWS). unfold owned_in in OWS'. apply Forall_cons_iff in OWS'.
  destruct OWS' as [(loS & hiS & HinS & HS1 & HS2) _]. cbn [fst snd] in HS1, HS2.
  unfold implM. apply impl_from_evt.
  eapply (dinit2_prefix _ S level strategy V lo jmsg jstate); try eassumption; try lia.
  - (* Z_STREAM_ERROR *)
    intros NOK a1 a2 a3 a4 a5 a6 a7 t0' t1' m' MU WM MI' STK' ZS'.
    rewrite (init2_bad _ _ _ _ _ NOK). ileave. apply implM_ret. apply evt_done. unfold gz_post.
    exists t0', t1', t2, (wz (-2)), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    assert (MUO : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
    { eapply munch_weaken; [| exact MU]. intros x [H1 H2]. pose proof (GzCall.outside_mem _ _ _ x HinS H2) as Hn.
      cbn [outside]. split; [exact H1| split; [lia| exact I]]. }
    destruct (L_own _ _ _ _ _ _ _ _ ENV MUO WM MI') as [ENV' FR'].
    split; [exact ENV'|]. split; [exact FR'|].
    split.
    { apply (GzCall.disj_all_keeps psegs _ Kx m m' MU WM). unfold disj_all in DJK |- *. refine (Forall_impl _ _ DJK).
      intros [a b] H. cbn [fst snd disjoint_from] in H |- *. lia. }
    cbn [dinit2_R]. split; [apply bv_eq; vm_compute; reflexivity|].
    split; [unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [unfold in_int, Z_STREAM_ERROR; lia|].
    split.
    { eapply rw_cells_transport; [exact ZH| exact MU| exact WM|]. cbn [disjoint_from zs_head cells_size csize Nat.add].
      change (Z.of_nat 48) with 48. lia. }
    unfold ZSTREAM_PUB.
    assert (ZR' : rw_cells psegs m' (S + 88) [CB 24 jrest]).
    { eapply rw_cells_transport; [exact ZR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
      change (Z.of_nat 24) with 24. lia. }
    assert (ALL : rw_cells psegs m' (S + 48) (dinit_priv jstate ++ [CB 24 jrest])).
    { apply GzCall.rw_cells_app_intro; [exact ZS'|]. replace (S + 48 + Z.of_nat (cells_size (dinit_priv jstate))) with (S + 88)
        by (cbn; lia). exact ZR'. }
    eexists. exact (rw_cells_cb _ _ _ ALL).
  - intros OK a3 a4 a5 a7 t0' t1' m' MU WM MI' STK' FR ZS'.
    destruct (dinit_ok_ranges _ _ OK) as [HLV HSG].
    rewrite (init2_good _ _ _ _ _ OK).
    assert (EUSP : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80)
      by (apply unsigned_lit; destruct STK as (X & _); lia).
    assert (SPp : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
    { rewrite EUSP. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia. rewrite Z.mod_add by lia. exact SP16. }
    (* the stream's public part and its last 24 bytes, untouched by the prefix *)
    assert (ZH1 : rw_cells psegs m' S (zs_head ni ai ti no ao to p1 p2)).
    { eapply rw_cells_transport; [exact ZH| exact MU| exact WM|]. cbn [disjoint_from zs_head cells_size csize Nat.add].
      change (Z.of_nat 48) with 48. lia. }
    assert (ZR1 : rw_cells psegs m' (S + 88) [CB 24 jrest]).
    { eapply rw_cells_transport; [exact ZR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
      change (Z.of_nat 24) with 24. lia. }
    assert (MUO : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
    { eapply munch_weaken; [| exact MU]. intros x [H1 H2]. pose proof (GzCall.outside_mem _ _ _ x HinS H2) as Hn.
      cbn [outside]. split; [exact H1| split; [lia| exact I]]. }
    destruct (L_own _ _ _ _ _ _ _ _ ENV MUO WM MI') as [ENV1 FR1].
    assert (ENVp : env c s m' O (wz (bv_unsigned sp + -80)) tp lo).
    { eapply (L_push c s m m' O sp _ tp lo ENV); [rewrite EUSP; destruct STK as (X & _); lia| exact MUO| exact WM| exact MI']. }
    assert (KX1 : keeps psegs Kx m m').
    { apply (GzCall.disj_all_keeps psegs _ Kx m m' MU WM). unfold disj_all in DJK |- *. refine (Forall_impl _ _ DJK).
      intros [a b] H. cbn [fst snd disjoint_from] in H |- *. lia. }
    ileave. unfold init2_body. change (gmalloc gops 5968) with (gmalloc gops (1 * 5968)).
    eapply call_zcalloc; [lia| lia| lia| exact ENVp| rewrite EUSP; lia| exact SPp| exact FRM|].
    intros r0 s1' m1 t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a Fa fca ENVa FRa KPa FCa Ra.
    replace (ret_pc (wz 0x18bb4)) with (wz 0x18bb4) by (apply bv_eq; vm_compute; reflexivity).
    (* what survives the call *)
    pose proof (L_mi _ _ _ _ _ _ _ ENVa) as MIa.
    pose proof (L_stk _ _ _ _ _ _ _ ENVa) as STKa. rewrite EUSP in STKa.
    apply (GzCall.rw_cells_agree psegs m' m1) in FR;
      [| intros x Hx; apply (L_above _ _ _ _ _ _ _ x FRa); [rewrite EUSP; cbn [cells_size csize Nat.add] in Hx; lia| exact I]].
    assert (ZSa : rw_cells psegs m1 (S + 48) (dinit_priv jstate)) by keepc ZS' KPa OWS.
    assert (ZHa : rw_cells psegs m1 S (zs_head ni ai ti no ao to p1 p2)) by keepc ZH1 KPa OWS.
    assert (ZRa : rw_cells psegs m1 (S + 88) [CB 24 jrest]) by keepc ZR1 KPa OWS.
    assert (KXa : keeps psegs Kx m m1).
    { eapply GzCall.keeps_trans; [exact KX1|].
      exact (DEnd.keeps_mix addr O (bv_unsigned sp) Kx m' m1 KO KPa
               (fun x Hx => L_above _ _ _ _ _ _ _ x FRa ltac:(rewrite EUSP; lia) I)). }
    assert (FRca : frame c s s1' m m1 sp []).
    { eapply L_trans; [exact FR1|]. exact (L_mono _ _ _ _ _ sp _ [] [] FRa ltac:(rewrite EUSP; lia) (fun x H => H)). }
    destruct r0 as [P|].
    + destruct Ra as (EA & P0 & P63 & PAL & PWR & (jks & JL & JB) & PFR).
      change (1 * 5968) with 5968 in *.
      pose proof (L_heap _ _ _ _ _ _ _ ENVa) as HBa. pose proof (L_img _ _ _ _ _ _ _ ENVa) as HIa.
      unfold fp_of in HBa, HIa. cbn [map fst snd] in HBa, HIa. apply Forall_cons_iff in HBa, HIa.
      destruct HBa as [PLO _]. destruct HIa as [PIMG _]. cbn [fst snd] in PLO, PIMG. change (img_ok (addr P) 5968) in PIMG.
      assert (PSEP : addr P + 5968 <= S \/ S + 112 <= addr P).
      { rewrite Forall_forall in PFR. specialize (PFR _ HinS). cbn [fst snd] in PFR. lia. }
      assert (CBs : rw_cells psegs m1 (addr P) [CB (Z.to_nat 5968) jks]).
      { split; [split|].
        - cbn [cells_wf cell_wf]. split; [apply Nat2Z.inj; rewrite Z2Nat.id by lia; exact JL| exact I].
        - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact JB.
        - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact PWR. }
      apply (implM_fresh P 5968 _ s1' _ _ (map bv_unsigned jks));
        [cbn [ms_mem]; rewrite GzCall.gz_bytes_unsigned; exact JB| unfold zlen; rewrite length_map; lia
        | apply GzCall.unsigned_bytes_range|].
      unfold implM. apply impl_from_evt.
      eapply (dinit2_state _ S (dinit_lv level) strategy lo (addr P) jstate jks 0%N cs0);
        [lia| lia| exact SIMG| lia| lia| lia| lia| lia| lia| exact STKa| exact FR| exact ZSa| exact MIa
        | right; split; [exact EA|]; split; [lia|]; split; [exact PIMG|]; split; [lia|]; split; [exact PSEP| exact CBs] | |].
      * intros E. exfalso. rewrite EA in E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia.
      * intros _ mzs CBzs t0s t1s t2s a3b a4b a5b a6b a7s t3s t4s t5s t6s m2 AGzs MU2 WM2 MI2 STK2 FR2 ZS2 GA2 GD2.
        assert (LOSP80 : lo <= bv_unsigned sp + -80) by lia.
        assert (LO0 : 0 <= lo) by (destruct STK as (X & _); exact X).
        assert (S63 : S + 112 < 2 ^ 63) by lia.
        pose (CA := fun mk sk Ok pW pP pH df =>
          carry c s m mzs lo sp tp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 S P (jkz jks) ni ai ti no ao to p1 p2 jrest Kx mk sk Ok pW pP pH df).
        assert (SW2 : seg_ok0 S P [(S + 48, S + 88); (addr P, addr P + 5968)]).
        { unfold seg_ok0. apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
        assert (CY2 : CA m2 s1' ((P, 5968) :: O) (jw (jkz jks) 96) (jw (jkz jks) 112) (jw (jkz jks) 120) false) by (eapply carry_init; eassumption).
        (* the window: zcalloc(opaque, 32768, 2) *)
        ileave. unfold i2_w. change (gmalloc gops 65536) with (gmalloc gops (32768 * 2)).
        eapply call_zcalloc; [lia| lia| lia| exact (proj1 CY2)| rewrite EUSP; lia| exact SPp| exact FCa|].
        intros rw s2' m3 t0b t1b t2b a0b a1b a2b a3c a4c a5c a6c a7b t3b t4b t5b t6b Fb fcb ENVb FRb KPb FCb Rb.
        replace (ret_pc (wz 0x18c5c)) with (wz 0x18c5c) by (apply bv_eq; vm_compute; reflexivity).
        change (32768 * 2) with 65536 in *.
        assert (CY3 : CA m3 s2' (match rw with Some p => (p, 65536) :: (P, 5968) :: O | None => (P, 5968) :: O end)
                        (jw (jkz jks) 96) (jw (jkz jks) 112) (jw (jkz jks) 120) false).
        { eapply carry_call; [eassumption ..| exact CY2
                              | apply incl_refl| exact ENVb| exact FRb| exact KPb]. }
        destruct (rb_facts rw a0b m3 _ lo c s2' _ tp ENVb Rb) as (A0b & BFw & BYw).
        apply implM_ofresh; [cbn [ms_mem]; destruct rw; [exact (proj2 BYw)| exact I]|]. intros jkW JW. cbn [ms_mem] in JW.
        assert (BCw : bcells m3 rw (gz_bytes jkW)) by (apply bcells_of; [destruct rw; [exact (proj1 BYw)| exact I]| exact JW]).
        set (Ow := match rw with Some p => (p, 65536) :: (P, 5968) :: O | None => (P, 5968) :: O end) in *.
        assert (INCw : incl (fp_of addr ((P, 5968) :: O)) (fp_of addr Ow)) by (subst Ow; destruct rw; [apply incl_tl|]; apply incl_refl).
        assert (INCbw : incl (fp_of addr (oblk rw 65536)) (fp_of addr Ow))
          by (subst Ow; destruct rw; [intros x [Hx|[]]; left; exact Hx| intros x []]).
        (* state->window = the result; the prev: zcalloc(opaque, 32768, 2) *)
        pose proof CY3 as (E3 & F3 & K3 & M3 & T3 & R3 & Z3 & H3 & Q3 & A3 & D3 & G3).
        unfold implM. apply impl_from_evt.
        eapply dinit2_win with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P) (jks := jkz jks) (b := 0%N) (cs := cs0); try lia; try exact SIMG; try exact PIMG; [exact T3| exact R3| exact Z3| exact A3| exact D3| exact M3|].
        intros a3d a4d m4 MU4 WM4 MI4 STK4 FR4 ZS4 GA4 GD4.
        assert (SW4 : seg_ok S P [(addr P, addr P + 212)]).
        { unfold seg_ok. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
        assert (CY4 : CA m4 s2' Ow a0b (jw (jkz jks) 112) (jw (jkz jks) 120) false).
        { eapply carry_seg with (df := false); [eassumption ..| exact CY3| exact INCw| exact SW4| exact MU4| exact WM4
                             | exact MI4| exact STK4| exact FR4| exact ZS4| exact GA4| exact GD4]. }
        assert (BCw4 : bcells m4 rw (gz_bytes jkW)).
        { eapply bcells_seg; [eassumption| eassumption| eassumption| eassumption| exact BCw| exact BFw| apply incl_refl
                              | exact SW4| exact MU4| exact WM4]. }
        ileave. unfold i2_p. change (gmalloc gops 65536) with (gmalloc gops (32768 * 2)).
        eapply call_zcalloc; [lia| lia| lia| exact (proj1 CY4)| rewrite EUSP; lia| exact SPp| exact FCb|].
        intros rp s3' m5 t0c t1c t2c a0c a1c a2c a3e a4e a5e a6e a7c t3c t4c t5c t6c Fc fcc ENVc FRc KPc FCc Rc.
        replace (ret_pc (wz 0x18c78)) with (wz 0x18c78) by (apply bv_eq; vm_compute; reflexivity).
        change (32768 * 2) with 65536 in *.
        assert (CY5 : CA m5 s3' (match rp with Some p => (p, 65536) :: Ow | None => Ow end) a0b (jw (jkz jks) 112) (jw (jkz jks) 120) false).
        { eapply carry_call; [eassumption ..| exact CY4
                              | exact INCw| exact ENVc| exact FRc| exact KPc]. }
        pose proof (bcells_call m4 m5 rw _ Ow BCw4 INCbw KPc) as BCw5.
        destruct (rb_facts rp a0c m5 _ lo c s3' _ tp ENVc Rc) as (A0c & BFp & BYp).
        apply implM_ofresh; [cbn [ms_mem]; destruct rp; [exact (proj2 BYp)| exact I]|]. intros jkP JP. cbn [ms_mem] in JP.
        assert (BCp : bcells m5 rp (gz_bytes jkP)) by (apply bcells_of; [destruct rp; [exact (proj1 BYp)| exact I]| exact JP]).
        set (Op := match rp with Some p => (p, 65536) :: Ow | None => Ow end) in *.
        assert (INCp : incl (fp_of addr ((P, 5968) :: O)) (fp_of addr Op))
          by (subst Op; destruct rp; [apply incl_tl|]; exact INCw).
        assert (INCwp : incl (fp_of addr Ow) (fp_of addr Op)) by (subst Op; destruct rp; [apply incl_tl|]; apply incl_refl).
        assert (INCbp : incl (fp_of addr (oblk rp 65536)) (fp_of addr Op))
          by (subst Op; destruct rp; [intros x [Hx|[]]; left; exact Hx| intros x []]).
        (* state->prev = the result; the head: zcalloc(opaque, 32768, 2) *)
        pose proof CY5 as (E5 & F5 & K5 & M5 & T5 & R5 & Z5 & H5 & Q5 & A5 & D5 & G5').
        unfold implM. apply impl_from_evt.
        eapply dinit2_prev with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P) (jks := jkz jks) (b := 0%N) (cs := cs0); try lia; try exact SIMG; try exact PIMG; [exact T5| exact R5| exact Z5| exact A5| exact D5| exact M5|].
        intros a3f a4f m6 MU6 WM6 MI6 STK6 FR6 ZS6 GA6 GD6.
        assert (CY6 : CA m6 s3' Op a0b a0c (jw (jkz jks) 120) false).
        { eapply carry_seg with (df := false); [eassumption ..| exact CY5| exact INCp| exact SW4| exact MU6| exact WM6
                             | exact MI6| exact STK6| exact FR6| exact ZS6| exact GA6| exact GD6]. }
        assert (BCw6 : bcells m6 rw (gz_bytes jkW)).
        { eapply bcells_seg; [eassumption| eassumption| eassumption| eassumption| exact BCw5| exact BFw| apply incl_refl
                              | exact SW4| exact MU6| exact WM6]. }
        assert (BCp6 : bcells m6 rp (gz_bytes jkP)).
        { eapply bcells_seg; [eassumption| eassumption| eassumption| eassumption| exact BCp| exact BFp| exact INCw
                              | exact SW4| exact MU6| exact WM6]. }
        ileave. unfold i2_h. change (gmalloc gops 65536) with (gmalloc gops (32768 * 2)).
        eapply call_zcalloc; [lia| lia| lia| exact (proj1 CY6)| rewrite EUSP; lia| exact SPp| exact FCc|].
        intros rh s4' m7 t0d t1d t2d a0d a1d a2d a3g a4g a5g a6g a7d t3d t4d t5d t6d Fd fcd ENVd FRd KPd FCd Rd.
        replace (ret_pc (wz 0x18c94)) with (wz 0x18c94) by (apply bv_eq; vm_compute; reflexivity).
        change (32768 * 2) with 65536 in *.
        assert (CY7 : CA m7 s4' (match rh with Some p => (p, 65536) :: Op | None => Op end) a0b a0c (jw (jkz jks) 120) false).
        { eapply carry_call; [eassumption ..| exact CY6
                              | exact INCp| exact ENVd| exact FRd| exact KPd]. }
        pose proof (bcells_call m6 m7 rw _ Op BCw6 (incl_tran INCbw INCwp) KPd) as BCw7.
        pose proof (bcells_call m6 m7 rp _ Op BCp6 INCbp KPd) as BCp7.
        destruct (rb_facts rh a0d m7 _ lo c s4' _ tp ENVd Rd) as (A0d & BFh & BYh).
        apply implM_ofresh; [cbn [ms_mem]; destruct rh; [exact (proj2 BYh)| exact I]|]. intros jkH JH. cbn [ms_mem] in JH.
        assert (BCh : bcells m7 rh (gz_bytes jkH)) by (apply bcells_of; [destruct rh; [exact (proj1 BYh)| exact I]| exact JH]).
        set (Oh := match rh with Some p => (p, 65536) :: Op | None => Op end) in *.
        assert (INCh : incl (fp_of addr ((P, 5968) :: O)) (fp_of addr Oh))
          by (subst Oh; destruct rh; [apply incl_tl|]; exact INCp).
        assert (INCph : incl (fp_of addr Op) (fp_of addr Oh)) by (subst Oh; destruct rh; [apply incl_tl|]; apply incl_refl).
        assert (INCbh : incl (fp_of addr (oblk rh 65536)) (fp_of addr Oh))
          by (subst Oh; destruct rh; [intros x [Hx|[]]; left; exact Hx| intros x []]).
        (* state->head = the result, lit_bufsize, high_water; the pending buffer: zcalloc(opaque, 16384, 4) *)
        pose proof CY7 as (E7 & F7 & K7 & M7 & T7 & R7 & Z7 & H7 & Q7 & A7 & D7 & G7).
        unfold implM. apply impl_from_evt.
        eapply dinit2_head with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P) (jks := jkz jks)
          (b := 0%N) (cs := cs0); try lia; try exact SIMG; try exact PIMG; [exact T7| exact R7| exact Z7| exact A7| exact D7| exact M7|].
        intros a3h m8 MU8 WM8 MI8 STK8 FR8 ZS8 GA8 GD8.
        assert (SW8 : seg_ok S P [(addr P, addr P + 212); (addr P + 5881, addr P + 5968)]).
        { unfold seg_ok. apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
        assert (CY8 : CA m8 s4' Oh a0b a0c a0d true).
        { eapply carry_seg with (df := false); [eassumption ..| exact CY7| exact INCh| exact SW8| exact MU8
                             | exact WM8| exact MI8| exact STK8| exact FR8| exact ZS8| exact GA8| exact GD8]. }
        assert (BCw8 : bcells m8 rw (gz_bytes jkW)).
        { eapply bcells_seg; [eassumption| eassumption| eassumption| eassumption| exact BCw7| exact BFw| apply incl_refl
                              | exact SW8| exact MU8| exact WM8]. }
        assert (BCp8 : bcells m8 rp (gz_bytes jkP)).
        { eapply bcells_seg; [eassumption| eassumption| eassumption| eassumption| exact BCp7| exact BFp| exact INCw
                              | exact SW8| exact MU8| exact WM8]. }
        assert (BCh8 : bcells m8 rh (gz_bytes jkH)).
        { eapply bcells_seg; [eassumption| eassumption| eassumption| eassumption| exact BCh| exact BFh| exact INCp
                              | exact SW8| exact MU8| exact WM8]. }
        ileave. unfold i2_b. change (gmalloc gops 65536) with (gmalloc gops (16384 * 4)).
        eapply call_zcalloc; [lia| lia| lia| exact (proj1 CY8)| rewrite EUSP; lia| exact SPp| exact FCd|].
        intros rb s5' m9 t0e t1e t2e a0e a1e a2e a3i a4i a5i a6i a7e t3e t4e t5e t6e Fe fce ENVe FRe KPe FCe Re.
        replace (ret_pc (wz 0x18cb8)) with (wz 0x18cb8) by (apply bv_eq; vm_compute; reflexivity).
        change (16384 * 4) with 65536 in *.
        assert (CY9 : CA m9 s5' (match rb with Some p => (p, 65536) :: Oh | None => Oh end) a0b a0c a0d true).
        { eapply carry_call; [eassumption ..| exact CY8
                              | exact INCh| exact ENVe| exact FRe| exact KPe]. }
        pose proof (bcells_call m8 m9 rw _ Oh BCw8 (incl_tran INCbw (incl_tran INCwp INCph)) KPe) as BCw9.
        pose proof (bcells_call m8 m9 rp _ Oh BCp8 (incl_tran INCbp INCph) KPe) as BCp9.
        pose proof (bcells_call m8 m9 rh _ Oh BCh8 INCbh KPe) as BCh9.
        destruct (rb_facts rb a0e m9 _ lo c s5' _ tp ENVe Re) as (A0e & BFb & BYb).
        apply implM_ofresh; [cbn [ms_mem]; destruct rb; [exact (proj2 BYb)| exact I]|]. intros jkB JBb. cbn [ms_mem] in JBb.
        assert (BCb : bcells m9 rb (gz_bytes jkB)) by (apply bcells_of; [destruct rb; [exact (proj1 BYb)| exact I]| exact JBb]).
        (* the four results are in (0x188e4) *)
        set (Ob := match rb with Some p => (p, 65536) :: Oh | None => Oh end) in *.
        assert (INCb : incl (fp_of addr ((P, 5968) :: O)) (fp_of addr Ob))
          by (subst Ob; destruct rb; [apply incl_tl|]; exact INCh).
        assert (EOb : Ob = oblk rb 65536 ++ oblk rh 65536 ++ oblk rp 65536 ++ oblk rw 65536 ++ (P, 5968) :: O)
          by (subst Ob Oh Op Ow; destruct rb, rh, rp, rw; reflexivity).
        pose proof CY9 as (E9 & F9 & K9 & M9 & T9 & R9 & Z9 & H9 & Q9 & A9 & D9 & G9).
        destruct (allS rw rp rh rb) eqn:AS.
        -- (* all four allocated: the state's last fields, then the tail-called deflateReset *)
           destruct (allS_true _ _ _ _ AS) as (pw & pp & ph & pb & -> & -> & -> & ->).
           cbn [oadr] in A0b, A0c, A0d, A0e. cbn [bfresh bcells] in BFw, BFp, BFh, BFb, BCw9, BCp9, BCh9, BCb.
           destruct BFw as (W0 & W1 & W2 & W3 & W4). destruct BFp as (Pp0 & Pp1 & Pp2 & Pp3 & Pp4).
           destruct BFh as (Hh0 & Hh1 & Hh2 & Hh3 & Hh4). destruct BFb as (Bb0 & Bb1 & Bb2 & Bb3 & Bb4).
           subst Ow Op Oh Ob. cbn [fp_of map fst snd] in W4, Pp4, Hh4, Bb4.
           apply Forall_cons_iff in W4. destruct W4 as [W4a W4].
           apply Forall_cons_iff in Pp4. destruct Pp4 as [Pp4a Pp4]. apply Forall_cons_iff in Pp4. destruct Pp4 as [Pp4b Pp4].
           apply Forall_cons_iff in Hh4. destruct Hh4 as [Hh4a Hh4]. apply Forall_cons_iff in Hh4. destruct Hh4 as [Hh4b Hh4].
           apply Forall_cons_iff in Hh4. destruct Hh4 as [Hh4c Hh4].
           apply Forall_cons_iff in Bb4. destruct Bb4 as [Bb4a Bb4]. apply Forall_cons_iff in Bb4. destruct Bb4 as [Bb4b Bb4].
           apply Forall_cons_iff in Bb4. destruct Bb4 as [Bb4c Bb4]. apply Forall_cons_iff in Bb4. destruct Bb4 as [Bb4d Bb4].
           cbn [fst snd] in W4a, Pp4a, Pp4b, Hh4a, Hh4b, Hh4c, Bb4a, Bb4b, Bb4c, Bb4d.
           (* the blocks pairwise apart, folded so that lia does not split them *)
           assert (Asw : apart (addr P) 5968 (addr pw) 65536) by (clear - W4a; unfold apart; lia). clear W4a.
           assert (Asp : apart (addr P) 5968 (addr pp) 65536) by (clear - Pp4b; unfold apart; lia). clear Pp4b.
           assert (Awp : apart (addr pw) 65536 (addr pp) 65536) by (clear - Pp4a; unfold apart; lia). clear Pp4a.
           assert (Ash : apart (addr P) 5968 (addr ph) 65536) by (clear - Hh4c; unfold apart; lia). clear Hh4c.
           assert (Awh : apart (addr pw) 65536 (addr ph) 65536) by (clear - Hh4b; unfold apart; lia). clear Hh4b.
           assert (Aph : apart (addr pp) 65536 (addr ph) 65536) by (clear - Hh4a; unfold apart; lia). clear Hh4a.
           assert (Asb : apart (addr P) 5968 (addr pb) 65536) by (clear - Bb4d; unfold apart; lia). clear Bb4d.
           assert (Awb : apart (addr pw) 65536 (addr pb) 65536) by (clear - Bb4c; unfold apart; lia). clear Bb4c.
           assert (Apb : apart (addr pp) 65536 (addr pb) 65536) by (clear - Bb4b; unfold apart; lia). clear Bb4b.
           assert (Ahb : apart (addr ph) 65536 (addr pb) 65536) by (clear - Bb4a; unfold apart; lia). clear Bb4a.
           (* ... and apart from the stream (each block misses the allocation holding it) *)
           assert (ASs : apart S 112 (addr P) 5968) by (clear - PSEP; unfold apart; lia).
           pose proof (proj1 (Forall_forall _ _) W4 _ HinS) as X; cbn [fst snd] in X.
           assert (ASw : apart S 112 (addr pw) 65536) by (clear - X HS1 HS2; unfold apart; lia). clear X.
           pose proof (proj1 (Forall_forall _ _) Pp4 _ HinS) as X; cbn [fst snd] in X.
           assert (ASp : apart S 112 (addr pp) 65536) by (clear - X HS1 HS2; unfold apart; lia). clear X.
           pose proof (proj1 (Forall_forall _ _) Hh4 _ HinS) as X; cbn [fst snd] in X.
           assert (ASh : apart S 112 (addr ph) 65536) by (clear - X HS1 HS2; unfold apart; lia). clear X.
           pose proof (proj1 (Forall_forall _ _) Bb4 _ HinS) as X; cbn [fst snd] in X.
           assert (ASb : apart S 112 (addr pb) 65536) by (clear - X HS1 HS2; unfold apart; lia). clear X.
           pose (L := mkDL S (addr P) (addr pw) (addr pp) (addr ph) (addr pb) 0 0).
           assert (LAY : dlay_ok L).
           { subst L. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab]; try change (2 * 32768) with 65536;
               first [ assumption | unfold blk_ok; repeat split; first [lia| assumption] | repeat split; lia ]. }
           assert (BEL : dlay_below L lo (bv_unsigned sp)).
           { subst L. unfold dlay_below, dbel_S, dbel_NI. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI].
             repeat split; first [exact SIMG| lia]. }
           destruct (cb24_split _ _ _ ltac:(destruct Q9 as [[[QL _] _] _]; exact QL) Q9) as (dt0 & p30 & adl0 & resv0 & ZR9).
           rewrite A0b, A0c, A0d in A9.
           change (i2_end (gfree gops) P (map bv_unsigned jks) (dinit_lv level) strategy (Some pw) (Some pp) (Some ph) (Some pb)
                     jkW jkP jkH jkB)
             with (@mret St _ (@inl (dstate ptr) Z (mkDState (dinitG2_of (G5 (gz_bytes (zero_past8 (map bv_unsigned jks))) (gz_bytes jkW)
                     (gz_bytes jkP) (gz_bytes jkH) (gz_bytes jkB)) cs0 (dinit_lv level) strategy) P pw pp ph pb))).
           rewrite gz_bytes_zero_past8.
           apply implM_ret. rewrite A0e.
           eapply evt_mono.
           { eapply dinit2_last_ok with (lv := dinit_lv level) (sg := strategy) (lo := lo) (jks := jkz jks) (b := 0%N)
               (cs := cs0) (L := L) (jkw := gz_bytes jkW) (jkp := gz_bytes jkP) (jkh := gz_bytes jkH) (jkb := gz_bytes jkB)
               (m1 := mzs) (dt0 := dt0) (p30 := p30) (adl0 := adl0) (resv0 := resv0);
               try lia; try exact SP16;
               [exact LAY| exact BEL| exact T9| exact R9| exact H9| exact Z9| exact ZR9| exact A9| exact D9| exact CBzs| exact G9
               | exact BCw9| exact BCp9| exact BCh9| exact BCb| exact (L_relro _ _ _ _ _ _ _ E9)| exact M9]. }
           intros ms' POST.
           destruct POST as (t0z & t1z & t2z & a0z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & mz & -> &
                             MUz & WMz & MIz & STKz & EA0 & ZSz & STz).
           unfold gz_post. exists t0z, t1z, t2z, a0z, a1z, a2z, a3z, a4z, a5z, a6z, a7z, t3z, t4z, t5z, t6z, Fe, fce, mz.
           split; [reflexivity|]. split; [exact FCe|].
           (* env: back at sp in m9; the reset's writes (stream, state, head) are the gz layer's own *)
           pose proof (stk_of_rw_cells psegs _ _ _ R9) as STK9F.
           assert (STK9' : stk psegs m9 (bv_unsigned (wz (bv_unsigned sp + -80))) (bv_unsigned sp))
             by (rewrite EUSP; destruct STK9F as (X1 & X2 & X3); split; [lia|]; split; [lia|];
                 intros a Ha; apply X3; cbn [cells_size csize] in *; lia).
           pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ E9 ENV ltac:(rewrite EUSP; lia) STK9') as ENVsp.
           assert (MUO' : munch ((lo, bv_unsigned sp) :: fp_of addr ((pb, 65536) :: (ph, 65536) :: (pp, 65536) :: (pw, 65536)
                                                                    :: (P, 5968) :: O)) m9 mz).
           { eapply munch_weaken; [| exact MUz]. subst L. cbn [dl_S dl_As dl_Ah]. apply sub_fp_of_in'.
             apply Forall_cons; [exists (lo, bv_unsigned sp); split; [left; reflexivity| cbn; lia]|].
             apply Forall_cons; [exists (loS, hiS); split; [right; do 5 right; exact HinS| cbn; lia]|].
             apply Forall_cons; [exists (addr P, addr P + 5968); split; [right; do 4 right; left; reflexivity| cbn; lia]|].
             apply Forall_cons; [exists (addr ph, addr ph + 65536); split; [right; right; left; reflexivity| cbn; lia]| apply Forall_nil]. }
           destruct (L_own _ _ _ _ _ _ _ _ ENVsp MUO' WMz MIz) as [ENVf FRf].
           split.
           { eapply L_perm; [| exact ENVf]. unfold dblocks. cbn [dd_s dd_w dd_p dd_h dd_b].
             apply Permutation_sym. eapply perm_trans; [apply Permutation_app_comm|].
             change ((pb, 65536) :: (ph, 65536) :: (pp, 65536) :: (pw, 65536) :: (P, 5968) :: O)
               with (rev [(P, 5968); (pw, 65536); (pp, 65536); (ph, 65536); (pb, 65536)] ++ O).
             apply Permutation_app_tail. apply Permutation_rev. }
           split; [eapply L_trans; [exact F9| exact FRf]|].
           split.
           { eapply GzCall.keeps_trans; [exact K9|]. apply (GzCall.disj_all_keeps psegs _ Kx m9 mz MUz WMz).
             unfold disj_all in DJK |- *. unfold kx_off in KO. rewrite Forall_forall in DJK, KO |- *. intros [a b] Hin.
             specialize (DJK _ Hin). cbn [fst snd disjoint_from] in DJK |- *. destruct DJK as (D1 & D2 & _).
             subst L. cbn [dl_S dl_As dl_Ah]. split; [exact D1|]. split; [exact D2|].
             destruct (KO _ Hin) as [OW|AB]; cbn [fst] in *.
             - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(a' & b' & Hin' & H1 & H2) _].
               cbn [fst snd] in H1, H2.
               pose proof (proj1 (Forall_forall _ _) PFR _ Hin') as F1. pose proof (proj1 (Forall_forall _ _) Hh4 _ Hin') as F2.
               cbn [fst snd] in F1, F2. split; [lia| split; [lia| exact I]].
             - split; [lia| split; [lia| exact I]]. }
           cbn [dinit2_R]. split; [rewrite EA0; reflexivity|].
           split; [reflexivity|]. split; [reflexivity|].
           unfold DReset.zs_raw in ZSz. apply rw_cells_app in ZSz. destruct ZSz as [ZP' ZQ'].
           split; [exists p1, p2; exact ZP'|].
           split.
           { unfold zrd. cbv zeta. split; [| split; [exact STz| apply DINV_INIT; [exact HLV| exact HSG]]].
             exists p30, resv0. cbn [cells_size csize DReset.zs_pub Nat.add] in ZQ'. change (Z.of_nat 48) with 48 in ZQ'.
             exact ZQ'. }
           split; [cbn [dd_x]; apply dinitG2_live|].
           split.
           { unfold dblocks, fp_of. cbn [map fst snd dd_s dd_w dd_p dd_h dd_b ivs_disjoint].
             repeat split; repeat (apply Forall_cons;
               [first [exact Asw| exact Asp| exact Ash| exact Asb| exact Awp| exact Awh| exact Awb| exact Aph| exact Apb| exact Ahb]|]);
               try apply Forall_nil. }
           split.
           { unfold dblocks, fp_of. cbn [map fst snd dd_s dd_w dd_p dd_h dd_b].
             repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
           unfold dblocks, fp_of. cbn [map fst snd dd_s dd_w dd_p dd_h dd_b].
           apply Forall_cons; [exact PFR|]. apply Forall_cons; [exact W4|]. apply Forall_cons; [exact Pp4|].
           apply Forall_cons; [exact Hh4|]. apply Forall_cons; [exact Bb4| apply Forall_nil].
        -- (* an allocation failed: status FINISH_STATE, msg, deflateEnd, Z_MEM_ERROR *)
           rewrite (i2_end_fail _ _ _ _ _ _ _ _ _ _ _ _ _ AS).
           pose proof (allS_false _ _ _ _ AS) as NUL.
           unfold implM. apply impl_from_evt.
           eapply dinit2_last_fail with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P) (jks := jkz jks)
             (b := 0%N) (cs := cs0) (pW := a0b) (pP := a0c) (pH := a0d); try lia; try exact SIMG; try exact PIMG;
             [| exact T9| exact R9| exact Z9| exact A9| exact D9| exact M9| exact (L_relro _ _ _ _ _ _ _ E9)|].
           { destruct NUL as [E|[E|[E|E]]]; rewrite E in *; cbn [oadr] in *;
               [left; exact A0b| right; left; exact A0c| right; right; left; exact A0d| right; right; right; exact A0e]. }
           intros a1j a2j a3j m10 MU10 WM10 MI10 STK10 FR10 ZS10 GA10 GD10.
           (* 1.4: the first segment's footprint is seg_ok0's (the memset); this one is seg_ok's *)
           assert (SW10 : seg_ok S P [(S + 48, S + 88); (addr P, addr P + 212)]).
           { unfold seg_ok. apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
           assert (MUO10 : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -80))) :: fp_of addr Ob) m9 m10)
             by (eapply munch_weaken; [| exact MU10]; eapply seg_sub; eassumption).
           destruct (L_own _ _ _ _ _ _ _ _ E9 MUO10 WM10 MI10) as [ENV10 FR10'].
           rewrite EOb in ENV10.
           rewrite A0b, A0c, A0d, A0e in GA10.
           ileave. change (i2_fail (gfree gops) P rw rp rh rb) with (dend_actk gops rb rh rp rw P (@mret St _ (@inr (dstate ptr) Z Z_MEM_ERROR))).
           eapply (dend_callK gops cpc_of cstack_of addr env frame CPC_FREE FREE L_mi L_stk L_sep L_own L_push L_pop L_loc
                     L_trans L_mono L_above L_refl _ _ O S 666 rb rh rp rw P (wz 0)
                     (wz (ds_window_size (s_setup (orc (jkz jks)) 0%N cs0 2 15 8))) (jp (jkz jks) 12 4)
                     (Kx ++ [(S, S + 56); (S + 88, S + 112)])).
           { right; right; right; reflexivity. }
           { lia. } { lia. } { lia. } { lia. }
           { exact OWS. }
           { apply Forall_app. split.
             - unfold kx_off in KO. refine (Forall_impl _ _ KO). intros iv [H|H]; [left; exact H| right; rewrite EUSP; lia].
             - apply Forall_cons; [left; eapply (DEnd.owned_in_shrink addr); [exact OWS| lia| lia]|].
               apply Forall_cons; [left; eapply (DEnd.owned_in_shrink addr); [exact OWS| lia| lia]| apply Forall_nil]. }
           { unfold disj_all. apply Forall_app. split.
             - unfold disj_all in DJS. refine (Forall_impl _ _ DJS). intros [a b] H. cbn [fst snd disjoint_from] in H |- *.
               destruct H as [H _]. split; [lia| exact I].
             - apply Forall_cons; [cbn; split; [lia| exact I]|]. apply Forall_cons; [cbn; split; [lia| exact I]| apply Forall_nil]. }
           { destruct rb; cbn [DEnd.opos bfresh] in *; [lia| exact I]. }
           { destruct rh; cbn [DEnd.opos bfresh] in *; [lia| exact I]. }
           { destruct rp; cbn [DEnd.opos bfresh] in *; [lia| exact I]. }
           { destruct rw; cbn [DEnd.opos bfresh] in *; [lia| exact I]. }
           { exact ENV10. }
           { exact (rw_cells_mid _ _ _ 1 4 (S + 56) ZS10 ltac:(cbn; lia)). }
           { exact (rw_cells_mid _ _ _ 0 4 (addr P) GA10 ltac:(cbn; lia)). }
           { exact (rw_cells_mid _ _ _ 18 4 (addr P + 96) GA10 ltac:(cbn; lia)). }
           { rewrite EUSP. lia. }
           { exact HCF. }
           { exact SPp. }
           { exact FCe. }
           intros s6' m11 t0k t1k t2k a0k a1k a2k a3k a4k a5k a6k a7k t3k t4k t5k t6k Fk fck ENV11 FR11 KP11 FC11 ZS11 EA11.
           replace (ret_pc (wz 0x18d60)) with (wz 0x18d60) by (apply bv_eq; vm_compute; reflexivity).
           apply implM_ret.
           (* the saved registers through the writes and deflateEnd *)
           assert (FRC10 : rw_cells psegs m10 (bv_unsigned sp + -80)
                             [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
           { eapply rw_cells_transport; [exact R9| exact MU10| exact WM10|]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
           assert (FRC11 : rw_cells psegs m11 (bv_unsigned sp + -80)
                             [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
           { apply (GzCall.rw_cells_agree psegs m10 m11 _ _ FRC10). intros x Hx.
             apply (L_above _ _ _ _ _ _ _ x FR11); [rewrite EUSP; cbn [cells_size csize Nat.add] in Hx; lia| exact I]. }
           pose proof (L_stk _ _ _ _ _ _ _ ENV11) as STK11. rewrite EUSP in STK11.
           pose proof (L_mi _ _ _ _ _ _ _ ENV11) as MI11.
           eapply dinit2_end_ret with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P)
             ; try lia; [exact STK11| exact FRC11| exact MI11|].
           intros a1l a2l a3l a4l a5l a6l a7l. apply evt_done. unfold gz_post.
           exists t0k, t1k, t2k, (wz (-4)), a1l, a2l, a3l, a4l, a5l, a6l, a7l, t3k, t4k, t5k, t6k, Fk, fck, m11.
           split; [reflexivity|]. split; [exact FC11|].
           pose proof (stk_of_rw_cells psegs _ _ _ FRC11) as STKF.
           assert (STKF' : stk psegs m11 (bv_unsigned (wz (bv_unsigned sp + -80))) (bv_unsigned sp))
             by (rewrite EUSP; destruct STKF as (X1 & X2 & X3); split; [lia|]; split; [lia|];
                 intros a Ha; apply X3; cbn [cells_size csize] in *; lia).
           split; [exact (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV11 ENV ltac:(rewrite EUSP; lia) STKF')|].
           split.
           { eapply L_trans; [eapply L_trans; [exact F9|]|].
             - exact (L_mono _ _ _ _ _ sp _ [] [] FR10' ltac:(rewrite EUSP; lia) (fun x H => H)).
             - exact (L_mono _ _ _ _ _ sp _ [] [] FR11 ltac:(rewrite EUSP; lia) (fun x H => H)). }
           split.
           { eapply GzCall.keeps_trans; [eapply GzCall.keeps_trans; [exact K9|]|].
             - apply (GzCall.disj_all_keeps psegs _ Kx m9 m10 MU10 WM10). eapply seg_disj; eassumption.
             - eapply GzCall.keeps_incl; [exact KP11| apply incl_appl, incl_refl]. }
           cbn [dinit2_R]. split; [apply bv_eq; vm_compute; reflexivity|].
           split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [unfold in_int, Z_MEM_ERROR; lia|].
           (* the stream's cells through the writes and deflateEnd *)
           assert (AG1 : GzCall.agree_on m10 m11 S 56)
             by (eapply GzCall.keeps_agree_iv; [exact KP11| apply in_or_app; right; left; reflexivity| lia| lia]).
           assert (AG2 : GzCall.agree_on m10 m11 (S + 88) 24)
             by (eapply GzCall.keeps_agree_iv; [exact KP11| apply in_or_app; right; right; left; reflexivity| lia| lia]).
           assert (ZH10 : rw_cells psegs m10 S (zs_head ni ai ti no ao to p1 p2)).
           { eapply rw_cells_transport; [exact H9| exact MU10| exact WM10|]. cbn [disjoint_from zs_head cells_size csize Nat.add]. lia. }
           assert (ZR10 : rw_cells psegs m10 (S + 88) [CB 24 jrest]).
           { eapply rw_cells_transport; [exact Q9| exact MU10| exact WM10|]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
           split; [apply (GzCall.rw_cells_agree psegs m10 m11 _ _ ZH10); intros y Hy; apply AG1; cbn [zs_head cells_size csize] in Hy; lia|].
           unfold ZSTREAM_PUB.
           assert (MSG10 : rw_cells psegs m10 (S + 48) [C8 (wz 0x1055e)])
             by exact (rw_cells_mid _ _ _ 0 1 (S + 48) ZS10 ltac:(cbn; lia)).
           pose proof (GzCall.rw_cells_agree psegs m10 m11 _ _ MSG10 ltac:(intros y Hy; apply AG1; cbn in Hy; lia)) as MSG11.
           pose proof (GzCall.rw_cells_agree psegs m10 m11 _ _ ZR10 ltac:(intros y Hy; apply AG2; cbn in Hy; lia)) as ZR11.
           assert (ZT : rw_cells psegs m11 (S + 56) ([C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)] ++ [CB 24 jrest])).
           { apply GzCall.rw_cells_app_intro; [exact ZS11|].
             replace (S + 56 + Z.of_nat (cells_size [C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)])) with (S + 88)
               by (cbn; lia). exact ZR11. }
           assert (ALL : rw_cells psegs m11 (S + 48)
                           ([C8 (wz 0x1055e)] ++ ([C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)] ++ [CB 24 jrest]))).
           { apply GzCall.rw_cells_app_intro; [exact MSG11|].
             replace (S + 48 + Z.of_nat (cells_size [C8 (wz 0x1055e)])) with (S + 56) by (cbn; lia). exact ZT. }
           eexists. exact (rw_cells_cb _ _ _ ALL).
    + (* the state's allocation failed: Z_MEM_ERROR, nothing allocated *)
      cbn in Ra. apply implM_ret.
      eapply (dinit2_state _ S (dinit_lv level) strategy lo 1 jstate [] 0%N cs0);
        [lia| lia| exact SIMG| lia| lia| lia| lia| lia| lia| exact STKa| exact FR| exact ZSa| exact MIa| left; exact Ra| |].
      * intros _ t0'' t1'' a1'' a2'' a3'' a4'' a5'' a6'' a7''. apply evt_done. unfold gz_post.
        exists t0'', t1'', t2a, (wz (-4)), a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3a, t4a, t5a, t6a, Fa, fca, m1.
        split; [reflexivity|]. split; [exact FCa|].
        pose proof (stk_of_rw_cells psegs _ _ _ FR) as STKF.
        assert (STKF' : stk psegs m1 (bv_unsigned (wz (bv_unsigned sp + -80))) (bv_unsigned sp))
          by (rewrite EUSP; destruct STKF as (X1 & X2 & X3); split; [lia|]; split; [lia|];
              intros a Ha; apply X3; cbn [cells_size csize] in *; lia).
        split; [exact (L_pop _ _ _ _ _ _ _ _ _ _ _ ENVa ENV ltac:(rewrite EUSP; lia) STKF')|].
        split; [exact FRca|]. split; [exact KXa|].
        cbn [dinit2_R]. split; [apply bv_eq; vm_compute; reflexivity|].
        split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [unfold in_int, Z_MEM_ERROR; lia|].
        split; [exact ZHa|]. unfold ZSTREAM_PUB.
        assert (ALL : rw_cells psegs m1 (S + 48) (dinit_priv jstate ++ [CB 24 jrest])).
        { apply GzCall.rw_cells_app_intro; [exact ZSa|].
          replace (S + 48 + Z.of_nat (cells_size (dinit_priv jstate))) with (S + 88) by (cbn; lia). exact ZRa. }
        eexists. exact (rw_cells_cb _ _ _ ALL).
      * intros E. exfalso. rewrite Ra in E. apply (f_equal bv_unsigned) in E. vm_compute in E. discriminate E.
Qed.

End DInit2Call.
