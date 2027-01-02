(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Frame SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Zlib_iface Z_dview Z_drep Z_dkit Zh_kit Z_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UW_DReset UW_DInit2 UW_DInit2b UW_DInit2c UW_DInstance
  UW_ZAlloc UW_DEnd UW_DEndBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UW_DInit2Call () := KReplay.lz_vm "##}zI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list!sF?prod!sF/!u@4Z!sd?bool00C;9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only4GzUW=UW_DInit2Call:!s1,3Mid5carry!t]25Logic3and00C!w{@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3add!siA;bv_unsigned!xm>Z03!xHG1K!w~A1C9!vxh2Gz;GzContracts5keeps!t&j3Lib5Image5useg!s}o3Mem7mem_inv!t|oFrame3stk!s{n4Step8rw_cells!xFB2I!uDnCells4cell00K!s~y5!uF<3nat!#4t-!sE71!tdz1!}7@2!xKj4GzUW:!#4D'b;dinit_priv2!}Um5GzRel7zs_head!u1z7!u1%A!#:V?!#3zj3GzW9DInstance3cs0!uLz8!uL%D1!t-~it_D!u6k1U7Z_dview8!sI$_onC4!#:/%5Lists4List4incl!yws5fp_ofK!#>L@1!#=f~!#=f/8owned_OP!#;-oDeflCalls!t,&inK!#>p;1!#9NtivlC!t>78eq_ind_r!#?e;2le!sB<>pow_pos_nonneg!sj>t!#5m?1!#A3<pow!#B974True00!s_<:pow!te&!w/82eq01!#Dr;:comparison!t2>7!sL%eI!|8'9micromega:ZM!s1';!s\%!x5$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#H/<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#GM-!uq81!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!tB=bool!zj4!{+,0!t:A=!t:0C!yw<4find!#MK~!#MK0EUSPm!#5>s7outside!#>mlP6GzCall;keeps_trans!#=jn7UW_DEnd9!t-%mix!u2u:!t&%incl!#4,?3!sD@1!#4,E8!{+<!#Ul&2K!#7t<1!#:A76!#:A$!v5u>!#M/&!sS%!#85;6of_natC!#JOr:!tK%size!}M6;ZifyClasses7rew_iff!sMB9and_morph!#>&8iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!#:/;3na!#;dH5!sJF3!z#u!#Gy+!#3?u!y\&keep!t,w?!#F,&_shrink!wpB;!zh&_revC:!#9C~!#9C%:!vz%keep!#=sH!xr7!#C4:2!syD5Psatz06!sOK2!tLN!#AME7!#=G~!#=G/6seg_ok!#=Hs5munch!s}uwmono!s}t<!t|$_weaken!wB~!wB17seg_sub!#;Iudisj_all!|O$s!#Sj~!#Sj0seg_disj!#FT8or00!#3D~!#3D'Edisjoint_from_forall'!#XH6;F!sB$_imp!#SP2!#:#,fst!sC=snd!#9vE6!zst=!u[0!t,tB!#A}'transport!#8sA8or!#@5%!tZm3Mem2wa!#A/73notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!tvj1U6Z_drepA!#:S$on_of_!#5W$!#C77eq!#K7%!#3p~!#3p3ok5!ugl;Z_!#c0$kit2jw!|h79incl!#En$!#4,~!#4,3sub5!#S{A2!t`~!t`19!#5g&5".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** plain DInitKit's rw_cells_recast' *)
Lemma rw_cells_recast' : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[Hwf Hb] Hw] Hwf' Eb.
  assert (Es : cells_size cs' = cells_size cs).
  { rewrite <- (cells_bytes_length cs' Hwf'), <- (cells_bytes_length cs Hwf), Eb. reflexivity. }
  split; [split|]; [exact Hwf'| rewrite Eb; exact Hb| rewrite Es; exact Hw].
Qed.

(** deflateInit2_'s state is not finished (GZIP_STATE) *)
Lemma dinitG2_live : forall G cs lv sg, ds_status (dinitG2_of G cs lv sg) <> FINISH_STATE.
Proof.
  intros G cs lv sg. unfold dinitG2_of.
  change (ds_status (dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) cs 2 15 8 lv sg 8)) with GZIP_STATE.
  unfold GZIP_STATE, FINISH_STATE. lia.
Qed.

(** gd_init2_of's parameter check is deflateInit2_'s ([UW_DInit2.dinit_ok]) *)
Lemma init2_cond : forall level strategy,
  ((if level =? Z_DEFAULT_COMPRESSION then 6 else level) <? 0) || (9 <? (if level =? Z_DEFAULT_COMPRESSION then 6 else level))
  || (strategy <? 0) || (Z_FIXED <? strategy) = negb (dinit_ok level strategy).
Proof.
  intros level strategy. unfold dinit_ok, dinit_lv, Z_DEFAULT_COMPRESSION, Z_FIXED.
  rewrite !Z.ltb_antisym, !negb_andb. reflexivity.
Qed.

Lemma Z_to_le_bytes_inv' : forall n (bs : list byte), length bs = n -> Z_to_le_bytes n (bytes_le_to_Z bs) = bs.
Proof. intros n bs <-. apply Zh_kit.Z_to_le_bytes_inv. Qed.

(** 24 unknown bytes as the stream's last cells (data_type, its pad, adler, reserved) *)
Lemma cb24_split : forall m A (bs : list byte), length bs = 24%nat -> rw_cells usegs m A [CB 24 bs] ->
  exists dt0 p30 adl0 resv0, rw_cells usegs m A [C4 dt0; CB 4 p30; C8 adl0; C8 resv0].
Proof.
  intros m A bs L H.
  exists (wz (bytes_le_to_Z (firstn 4 bs))), (firstn 4 (skipn 4 bs)), (wz (bytes_le_to_Z (firstn 8 (skipn 8 bs)))),
         (wz (bytes_le_to_Z (skipn 16 bs))).
  apply (rw_cells_recast' m A [CB 24 bs] _ H).
  - cbn [cells_wf cell_wf]. split; [exact I|]. split; [rewrite length_firstn, length_skipn; lia|]. repeat split.
  - cbn [cells_bytes cbytes]. rewrite Z_dinit_kit.le4_Z, !Z_dinit_kit.le8_Z.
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

Lemma gz_zero_past8 : forall jks : list byte, gz_bytes (DInstance.zero_past8 (map bv_unsigned jks)) = jkz jks.
Proof.
  intros jks. unfold DInstance.zero_past8. rewrite firstn_map.
  pose proof (GzCall.gz_bytes_unsigned (firstn 8 jks)) as E. unfold gz_bytes in E |- *.
  rewrite map_app, E, map_repeat. unfold jkz, sub. cbn [skipn]. reflexivity.
Qed.

(** gd_init2_of past the parameter check, in pieces (one per allocation) *)
Section Pieces.
Context {St ptr : Type}.
Variables (mal : Z -> @M St (option ptr)) (fre : option ptr -> @M St unit) (fresh : ptr -> Z -> @M St (list Z)).

Definition i2_end (p0 : ptr) (j0 : list Z) (lv sg : Z) (rw rp rh rb : option ptr) (jw jp jh jb : list Z)
    : @M St (dstate ptr + Z) :=
  match rw, rp, rh, rb with
  | Some pw, Some pp, Some ph, Some pb =>
      mret (inl (mkDState (dinitG2_of (G5 (gz_bytes (DInstance.zero_past8 j0)) (gz_bytes jw) (gz_bytes jp) (gz_bytes jh) (gz_bytes jb)) cs0 lv sg)
                          p0 pw pp ph pb))
  | _, _, _, _ =>
      mbind (UW_DInstance.ofree fre rb) (fun _ => mbind (UW_DInstance.ofree fre rh) (fun _ => mbind (UW_DInstance.ofree fre rp) (fun _ =>
      mbind (UW_DInstance.ofree fre rw) (fun _ => mbind (fre (Some p0)) (fun _ => mret (inr Z_MEM_ERROR))))))
  end.
Definition i2_b p0 j0 lv sg rw rp rh jw jp jh : @M St (dstate ptr + Z) :=
  mbind (mal 65536) (fun rb => mbind (UW_DInstance.ofresh fresh rb 65536) (fun jb => i2_end p0 j0 lv sg rw rp rh rb jw jp jh jb)).
Definition i2_h p0 j0 lv sg rw rp jw jp : @M St (dstate ptr + Z) :=
  mbind (mal 65536) (fun rh => mbind (UW_DInstance.ofresh fresh rh 65536) (fun jh => i2_b p0 j0 lv sg rw rp rh jw jp jh)).
Definition i2_p p0 j0 lv sg rw jw : @M St (dstate ptr + Z) :=
  mbind (mal 65536) (fun rp => mbind (UW_DInstance.ofresh fresh rp 65536) (fun jp => i2_h p0 j0 lv sg rw rp jw jp)).
Definition i2_w p0 j0 lv sg : @M St (dstate ptr + Z) :=
  mbind (mal 65536) (fun rw => mbind (UW_DInstance.ofresh fresh rw 65536) (fun jw => i2_p p0 j0 lv sg rw jw)).
Definition init2_body (lv sg : Z) : @M St (dstate ptr + Z) :=
  mbind (mal 5968) (fun r0 =>
  match r0 with
  | None => mret (inr Z_MEM_ERROR)
  | Some p0 => mbind (fresh p0 5968) (fun j0 => i2_w p0 j0 lv sg)
  end).

Definition allS (rw rp rh rb : option ptr) : bool :=
  match rw, rp, rh, rb with Some _, Some _, Some _, Some _ => true | _, _, _, _ => false end.

Definition i2_fail (p0 : ptr) (rw rp rh rb : option ptr) : @M St (dstate ptr + Z) :=
  mbind (UW_DInstance.ofree fre rb) (fun _ => mbind (UW_DInstance.ofree fre rh) (fun _ => mbind (UW_DInstance.ofree fre rp) (fun _ =>
  mbind (UW_DInstance.ofree fre rw) (fun _ => mbind (fre (Some p0)) (fun _ => mret (inr Z_MEM_ERROR)))))).

Lemma i2_end_fail : forall p0 j0 lv sg rw rp rh rb jw jp jh jb, allS rw rp rh rb = false ->
  i2_end p0 j0 lv sg rw rp rh rb jw jp jh jb = i2_fail p0 rw rp rh rb.
Proof using. intros p0 j0 lv sg [?|] [?|] [?|] [?|] jw jp jh jb H; try discriminate H; reflexivity. Qed.

Lemma allS_false : forall rw rp rh rb, allS rw rp rh rb = false -> rw = None \/ rp = None \/ rh = None \/ rb = None.
Proof using. intros [?|] [?|] [?|] [?|] H; try discriminate H; auto. Qed.

Lemma allS_true : forall rw rp rh rb, allS rw rp rh rb = true ->
  exists pw pp ph pb, rw = Some pw /\ rp = Some pp /\ rh = Some ph /\ rb = Some pb.
Proof using. intros [pw|] [pp|] [ph|] [pb|] H; try discriminate H. exists pw, pp, ph, pb. auto. Qed.

Lemma init2_good : forall level strategy,
  dinit_ok level strategy = true -> gd_init2_of mal fre fresh level strategy = init2_body (dinit_lv level) strategy.
Proof using. intros level strategy H. unfold gd_init2_of. cbv zeta. rewrite init2_cond, H. reflexivity. Qed.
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

Local Notation call := (call_contract usegs env frame).

Definition malloc16_spec : Prop :=
  forall (O : list (ptr * Z)) (n : Z), 0 < n < 2 ^ 32 ->
  call (cpc_of CMalloc) (cstack_of CMalloc) O (gmalloc gops n) [] (fp_of addr O)
    (fun r => match r with Some p => (p, n) :: O | None => O end)
    (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = wz n)
    (fun r _ m' a0' =>
       match r with
       | None => a0' = wz 0
       | Some p =>
           a0' = wz (addr p) /\ 0 < addr p /\ addr p + n < 2 ^ 63 /\ addr p mod 16 = 0 /\ wr_at usegs m' (addr p) n
           /\ (exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at usegs m' (addr p) bs)
           /\ Forall (fun iv => addr p + n <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).

Hypothesis CPC_MALLOC : cpc_of CMalloc = 0x27ff8.
Hypothesis CPC_FREE : cpc_of CFree = 0x27eb8.
Hypothesis MALLOC : malloc16_spec.
Hypothesis FREE : free_spec usegs gops cpc_of cstack_of addr env frame.
Hypothesis FRESH : gfresh_spec usegs gops addr.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_loc : law_frame_local usegs env frame.
Hypothesis L_refl : law_frame_refl frame.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x63000.
Hypothesis L_loimg : law_lo_img env 0x63000.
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
           /\ wr_at usegs m' (addr p) (items * size)
           /\ (exists bs : list byte, Z.of_nat (length bs) = items * size /\ bytes_at usegs m' (addr p) bs)
           /\ Forall (fun iv => addr p + items * size <= fst iv \/ snd iv <= addr p) (fp_of addr O)
       end).
Proof using MALLOC CPC_MALLOC cpc_of.
  intros O items size HI HS HN. unfold call_contract.
  intros until lo. intros ENV [-> ->] LO SP16 FRM.
  eapply implM_evt with (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (items * size)) (wz items) (wz size)
                                                      a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                                 F (wz 0x27ff8) fc None m (seg_rom usegs)).
  - unfold Z_ZCALLOC. zstep. zstep. zstep. zstep.
    first [ assert (EL : Z.land (size * items) 4294967295 = items * size)
              by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small; nia);
            rewrite EL
          | assert (EM : (size * items) mod 4294967296 = items * size) by (rewrite Z.mod_small; nia); rewrite EM ].
    apply evt_done. reflexivity.
  - intros ms' ->. rewrite <- CPC_MALLOC. eapply (MALLOC O (items * size)); [lia| exact ENV| reflexivity| exact LO| exact SP16| exact FRM].
Qed.

(** The model learns a fresh block's bytes from memory, with no step. *)
Lemma implM_fresh : forall {B : Type} p n (k : list Z -> @M St B) s Q ms bs,
  bytes_at usegs (ms_mem ms) (addr p) (gz_bytes bs) -> zlen bs = n -> Forall (fun c => 0 <= c < 256) bs ->
  implM usegs (k bs) s Q ms -> implM usegs (mbind (gfresh gops p n) k) s Q ms.
Proof using FRESH.
  intros B p n k s Q ms bs Hb Hn Hr Hk. eapply implM_bind.
  - apply (FRESH p n s (fun bs' s' ms' => bs' = bs /\ s' = s /\ ms' = ms) ms bs Hb Hn Hr). auto.
  - intros a s' ms' (-> & -> & ->). exact Hk.
Qed.

(** A TRY'd fresh: the bytes of a non-NULL block, none for NULL. *)
Lemma implM_ofresh : forall {B : Type} (r : option ptr) n (k : list Z -> @M St B) s Q ms,
  (match r with None => True | Some p => exists bs : list byte, Z.of_nat (length bs) = n /\ bytes_at usegs (ms_mem ms) (addr p) bs end) ->
  (forall j, (match r with None => j = [] | Some p => zlen j = n /\ bytes_at usegs (ms_mem ms) (addr p) (gz_bytes j) end) ->
     implM usegs (k j) s Q ms) ->
  implM usegs (mbind (UW_DInstance.ofresh (gfresh gops) r n) k) s Q ms.
Proof using FRESH.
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
     frame c s s' m m' sp [] -> keeps usegs (fp_of addr O) m m' -> frm0 fc' ->
     (match r with
      | None => a0' = wz 0
      | Some p =>
          a0' = wz (addr p) /\ 0 < addr p /\ addr p + items * size < 2 ^ 63 /\ addr p mod 16 = 0
          /\ wr_at usegs m' (addr p) (items * size)
          /\ (exists bs : list byte, Z.of_nat (length bs) = items * size /\ bytes_at usegs m' (addr p) bs)
          /\ Forall (fun iv => addr p + items * size <= fst iv \/ snd iv <= addr p) (fp_of addr O)
      end) ->
     implM usegs (k r) s' Q (MS (mkR rr sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                                   s10 s11 t3' t4' t5' t6') F' (ret_pc rr) fc' None m' (seg_rom usegs))) ->
  implM usegs (mbind (gmalloc gops (items * size)) k) s Q
    (MS (mkR rr sp gp tp t0 t1 t2 s0 s1 a0 (wz items) (wz size) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_ZCALLOC) fc None m (seg_rom usegs)).
Proof using MALLOC CPC_MALLOC cpc_of.
  intros until lo. intros HI HS HN ENV LO SP16 FRM KC.
  eapply implM_bind; [eapply (zcalloc16 O items size HI HS HN); [exact ENV| split; reflexivity| exact LO| exact SP16| exact FRM]|].
  intros r s' ms' P.
  destruct P as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' &
                 F' & fc' & m' & E & FC' & ENV' & FR' & KP' & R'). subst ms'.
  exact (KC r s' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' ENV' FR' KP' FC' R').
Qed.

Lemma owned_bounds : forall c s m O sp tp lo W, env c s m O sp tp lo -> owned_in addr O W ->
  Forall (fun iv => 0 < fst iv /\ snd iv <= lo) W.
Proof using L_pos L_heap.
  intros c s m O sp tp lo W E OW. pose proof (L_heap _ _ _ _ _ _ _ E) as HB. pose proof (L_pos _ _ _ _ _ _ _ E) as HI.
  rewrite Forall_forall in HB, HI. unfold owned_in in OW. refine (Forall_impl _ _ OW).
  intros iv (lo' & hi' & Hin & H1 & H2). specialize (HB _ Hin). specialize (HI _ Hin). cbn in HB, HI. lia.
Qed.

(** An interval below 0x10000 or above the image, folded: [lia] does not split it. *)
Definition img_ok (A n : Z) : Prop := A + n <= 0x10000 \/ 0x63000 <= A.

Lemma owned_img : forall c s m O sp tp lo a n, env c s m O sp tp lo -> owned_in addr O [(a, a + n)] -> img_ok a n.
Proof using L_img.
  intros c s m O sp tp lo a n E OW. pose proof (L_img _ _ _ _ _ _ _ E) as HI. rewrite Forall_forall in HI.
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
  specialize (HI _ Hin). cbn in H1, H2, HI. unfold img_ok. lia.
Qed.

(** The kept intervals miss the free stack and the stream. *)
Lemma kx_disj : forall c s m O sp tp lo Kx S, env c s m O sp tp lo -> kx_off addr O sp Kx -> disj_all [(S, S + 112)] Kx ->
  disj_all [(lo, bv_unsigned sp); (S, S + 112)] Kx.
Proof using L_sep.
  intros c s m O sp tp lo Kx S E KO DJ. pose proof (L_sep _ _ _ _ _ _ _ E) as SEP. rewrite Forall_forall in SEP.
  unfold disj_all, kx_off in *. rewrite Forall_forall in KO, DJ |- *. intros [a b] Hin.
  specialize (DJ _ Hin). cbn [fst snd disjoint_from] in DJ |- *. destruct DJ as [DJ _].
  split; [| split; [exact DJ| exact I]].
  destruct (KO _ Hin) as [OW|AB]; cbn [fst] in *; [| lia].
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin' & H1 & H2) _].
  cbn [fst snd] in H1, H2. specialize (SEP _ Hin'). cbn in SEP. lia.
Qed.

Ltac keepc H KP OW :=
  eapply (UW_DEnd.cells_keep addr); [eapply (UW_DEnd.owned_in_shrink addr); [exact OW| lia| cbn [cells_size csize zs_head dinit_priv]; lia]
                                 | exact KP| exact H].

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM usegs c s Q ms)
  | _ => idtac
  end.

Definition dinit2_R (S ni ai ti no ao to : Z) (p1 p2 : list byte) (O : list (ptr * Z))
    : (dstate ptr + Z) -> St -> mem -> word -> Prop :=
  fun r _ m' a0' =>
    match r with
    | inl d =>
        a0' = gzw Z_OK /\ d_tin d = 0 /\ d_tout d = 0
        /\ (exists p1' p2', rw_cells usegs m' S (zs_head ni ai 0 no ao 0 p1' p2'))
        /\ zrd addr dinv m' S d /\ ds_status (dd_x d) <> FINISH_STATE
        /\ ivs_disjoint (fp_of addr (dblocks d))
        /\ Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (fp_of addr (dblocks d))
        /\ Forall (fun iv => Forall (fun jv => snd iv <= fst jv \/ snd jv <= fst iv) (fp_of addr O))
                  (fp_of addr (dblocks d))
    | inr rc =>
        a0' = gzw rc /\ rc <> Z_OK /\ in_int rc
        /\ rw_cells usegs m' S (zs_head ni ai ti no ao to p1 p2)
        /\ (exists j, rw_cells usegs m' (S + ZSTREAM_PUB) [CB 64 j])
    end.

Lemma sub_fp_of_in' : forall W W', Forall (fun iv => exists jv, In jv W' /\ fst jv <= fst iv /\ snd iv <= snd jv) W ->
  sub_fp W W'.
Proof using.
  unfold sub_fp. induction W as [|[a b] W IH]; intros W' HF x Hx; cbn; [exact I|].
  apply Forall_cons_iff in HF. destruct HF as [([l h] & Hin & H1 & H2) HF]. cbn in H1, H2.
  split; [| exact (IH W' HF x Hx)]. intros Hab. apply (GzCall.outside_mem W' l h x Hin Hx). lia.
Qed.

Lemma disjoint_from_forall' : forall W a n, Forall (fun jv => a + n <= fst jv \/ snd jv <= a) W -> disjoint_from W a n.
Proof using.
  induction W as [|[x y] W IH]; intros a n H; cbn; [exact I|].
  apply Forall_cons_iff in H. destruct H as [H1 H2]. cbn in H1. split; [exact H1| apply IH; exact H2].
Qed.

Lemma agree_keep : forall Ok lo' hi' m1 mk mk', agree_on lo' hi' m1 mk -> owned_in addr Ok [(lo', hi')] ->
  keeps usegs (fp_of addr Ok) mk mk' -> 0 <= lo' -> hi' <= 2 ^ 64 -> agree_on lo' hi' m1 mk'.
Proof using.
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
Variables (c : Cl) (s : St) (m m1 mz : mem) (O : list (ptr * Z)) (lo : Z)
  (sp tp gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (S : Z) (P : ptr) (jks junkF : list byte)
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
Local Notation FRC := [CB 8 junkF; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Local Notation OP := ((P, 5968) :: O).

Lemma EUSPm : bv_unsigned spi = bv_unsigned sp + -80.
Proof using LOSP SPB PLO P0 S0 P S lo addr ptr. apply unsigned_lit. lia. Qed.

Definition carry (mk : mem) (sk : St) (Ok : list (ptr * Z)) (pW pP pH : word) (dfin : bool) : Prop :=
  env c sk mk Ok spi tp lo /\ frame c s sk m mk sp [] /\ keeps usegs Kx m mk /\ mem_inv usegs mk
  /\ stk usegs mk lo (bv_unsigned sp + -80) /\ rw_cells usegs mk (bv_unsigned sp + -80) FRC
  /\ rw_cells usegs mk (S + 48) (dinit_priv2 (addr P)) /\ rw_cells usegs mk S (zs_head ni ai ti no ao to p1 p2)
  /\ rw_cells usegs mk (S + 88) [CB 24 jrest]
  /\ rw_cells usegs mk (addr P) (dinit_A S jks 0%N cs0 pW pP pH)
  /\ rw_cells usegs mk (addr P + 5881) (if dfin then dinit_D1 jks 0%N cs0 else dinit_D0 jks 0%N cs0)
  /\ agree_on (addr P + 212) (addr P + 5881) mz mk.

Lemma owned_OP : forall Ok, incl (fp_of addr OP) (fp_of addr Ok) ->
  owned_in addr Ok [(addr P, addr P + 5968)] /\ owned_in addr Ok [(S, S + 112)] /\ incl (fp_of addr O) (fp_of addr Ok).
Proof using OWS.
  intros Ok INC. assert (INCO : incl (fp_of addr O) (fp_of addr Ok)) by (intros x Hx; apply INC; right; exact Hx).
  split; [| split; [apply (UW_DEnd.owned_in_incl addr O); [exact INCO| exact OWS]| exact INCO]].
  apply (UW_DEnd.owned_in_incl addr OP); [exact INC|]. apply (UW_DEnd.owned_in_blk addr). left. reflexivity.
Qed.

Ltac szs := cbn [cells_size csize dinit_A dsA_raw dinit_D0 dinit_D1 dsD_raw dinit_priv2 dinit_priv zs_head Nat.add]; lia.
Ltac keepc2 H KP OW :=
  eapply (UW_DEnd.cells_keep addr); [eapply (UW_DEnd.owned_in_shrink addr); [exact OW| lia| szs]| exact KP| exact H].

Lemma carry_call : forall mk sk Ok mk' sk' Ok' pW pP pH df,
  carry mk sk Ok pW pP pH df -> incl (fp_of addr OP) (fp_of addr Ok) ->
  env c sk' mk' Ok' spi tp lo -> frame c sk sk' mk mk' spi [] -> keeps usegs (fp_of addr Ok) mk mk' ->
  carry mk' sk' Ok' pW pP pH df.
Proof using LOSP SPB PLO P0 S0 OWS KO L_above L_mono L_trans L_stk L_mi.
  ltac2:(KReplay.run1z (kr_t_UW_DInit2Call ()) [] "#%Y_p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG'pB1!t-$8p,2Stg002]S19g003=S1:p,3ptrg003]S1;O2S1<O1S1=Q!sV&Q1=Q17!s%%g004;S1>g004[S1?f9f8f7f3f2f1f0O7g006JS1@p,3envp,1cf9f:f8g006eQ16g007KS1Ag007hS1BQ16p,2spO2S1Cg008R!uf290S1D!s4$!ul$S1EO1S1F!s2%GO1S1HO1S1IO2S1JO2S1Kp,2tpp,2loO7Q1@p,5framep,1cp,1sf9p,1mf:!tE$g009US1LQ1:Q1;Q!ut%MO1S1N!sc$g00:5S1Og00;QS1Pp,2Kx!sf%O4!sF%<hS1QQ1Pf:O2!s8%>?S1R!s8$!tT$Q1J!sR'?TS1S!s@$Q1Jg00@mS1Tg00AMS1Ug00BeS1Vg00D=S1WQ!s%7g00D\S1X!uv%YO1S1Z!xR%!s8%[p,5junkFO2Q1TQ!s|$E;S1\p,2s7O1!s;%Q!s6%6!s625!s624!s623!s622!s621!s620!s61raO1Q1LQ1UO1O3!s$5S1]!vG$Q!vB+Ap,1Sg00FSS1^!{r1D!y#+_!s,%`!s,%aO2S1bg00G1p,4addrp,1P!sB%c!t,0!t&&HTp,2nip,2aip,2tip,2nop,2aop,2top,2p1p,2p2O8S1d!tp7Q!tk0DQ!zb%eO1S1f!w_'gO2S1h!v,'VQ!xN:!s%=[!xU,!s$9S1ip,5jrestO2!w-,S1j!um2!v4-g00IlS1kp,1Sp,3jksg00KKS1lg00KiS1mf4f3f2O7!un5!sm-!uw$D!uw-!s%/f!ty7nO2S1oQ1>Q19!tw$f1g00MB!tS%Q1lQ1mO3S1pg00Nb!s<3qi204dfinn01120000!s'$S1rO4g00PBS1s!tr8!to+!s+%_!tc1tO2S1uQ1op,2mzf:O4O2!s$5g00Q\S1vQ1Mg00R5S1w!#6@$!t=&!xR$<g00SKS1x!sA%Q1;p,1PQ!{+6!s+/e!vI5O1S1yO4p,1O!|2%zQ!t>2f9O3O3!#6o,8f9f7Q!#5_0!#5\-f<f9f=f:Q1KQ!#5>$OQ1P!s}4<O3f>f;O4Q1?f<f;f:!#8;%6O7!#9G$!s+5f0!tV-;f<!t3$!#77B<p,1mf=p,2sp!t_&@!tb%!#6m+=!z>&QQ1Pf=O2!s3$R!s3$!#6c/!z`&=Q1JQ!#3U0=Q1bQ!~a1=!}s%d!sM2hQ!|A1=!y^2!|<-!zQ%f7f6f5!|21=Q!{E14Q1pQ1q!zo1O4Q1sQ!z1-=!z19!vT7=!v6$>!vT@>!vT/>!vT/>!vT7>!vT5>!vT5>!vT6>!vT5>!vTD!yb&!sn2!vT05!vTH>!vT7Q!}X$Q!|>6=!|>2<f=f;!|>?@f=fAf>!|>B@O3fBf?O!|>$@f?f>f=!|F%!|>A!xF2?!x$$@!xF@A!xF/A!xF/A!xF7A!xF5A!xF5A!xF6A!xF5A!xFD;f:f9!xF1A!xF28!xFHA!xF9!v,4B!v,/B!v,/B!v,7B!v,5B!v,5B!v,6B!v,5B!v,D!xq&!sn2!v,09!v,HB!v,5!{K=A!{K2@fAf?!{K?DfAfEfB!{KBDO3fFfCO!{K$DfCfBfA!{S%!{K?!ww3D!ww/E!ww/E!ww7E!ww5E!ww5E!ww6E!ww5E!wwD!}p$!ww1E!ww2<!wwHE!ww7!um'F!um/F!um7F!um5F!um5F!um6F!um5F!umD!x4&!sn2!um0=!umHF!um3!zd=E!zd2DfEfC!zd?HfEfIfF!zdBHO3fJfG!zd%HfGfFfE!zl%!zdA!w_$H!w_/I!w_7I!w_5I!w_5I!w_6I!w_5I!w_D!|s$!w_1I!w_2@!w_HI!w_5!u^'J!u^7J!u^5J!u^5J!u^6J!u^5J!u^D!wg&!sn2!u^0A!u^HJ!u^1!z==I!z=2HfIfG!z=?LfIfMfJ!z=BLO3fNfK!z=%LfKfJfI!zE%!z=A!wP$L!wP7M!wP5M!wP5M!wP6M!wP5M!wPD!|?$!wP1M!wP2D!wPHM!wP3!su'N!uG5N!uG5N!uG6N!uG5N!uGD!wC&!sn2!uG0E!uGHN!uG/!yo=M!yo2LfMfK!yo?PfMfQfN!yoBPO3fRfO!yo%PfOfNfM!yw%!yoA!ug$P!w95Q!w95Q!w96Q!w95Q!w9D!{\$!w91Q!w92H!w9HQ!w91!ss'R!u25R!u26R!u25R!u2D!vq&!sn2!u20I!u2HR!u2,!yC=Q!yC2PfQfO!yC?TfQfUfR!yCBTO3fVfS!yC%TfSfRfQ!yK%!yCFT!v|5U!v|6U!v|5U!v|D!zu$!v|1U!v|2L!v|HU!v|/!sq'V!tu6V!tu5V!tuD!vI&!sn2!tu0M!tuHV!tu'!xq=U!xq2TfUfS!xq?XfUfYfV!xqBXO3fZfW!xq%XfWfVfU!xy%!xqFX!vg6Y!vg5Y!vgD!z8$!vg1Y!vg2P!vgHY!vg,!so'Z!t_5Z!t_D!ux&!s[0!t_2Q!t_HZ!t_%!xF=Y!xF2XfYfW!xF?\fYf]fZ!xFB\O3f^f[!xF%\f[fZfY!xN%!xFF\!vQ5]!vQD!yQ$!vQ1]!vQ2T!vQH]!vQ'!sm'^!tJD!uO&!tJ/^!tJ2U!tJH^O4!ws?]!ws2\f]f[!ws?`f]faf^!wsB`O3fbf_!ws%`f_f^f]!w{%!wsF`!v<D!xi$!v<1a!v<2X!v<Ha!v<%!sk'b!sk2Y!skHbO4!w#=a!w#2`faf_!w#?dfafefb!w#BdO3S1{fffc!w&%dfcfbfa!w2%!w&Fd!u`2[!u`He!u`0{!uO0cfd!u+$!uO<gfdfhfe!uOBgO3fiffO4g00Skfhf3!wg$g00U]S1|!sS1!#sb$MQ1x!#zh$!yO2!#`E2yO2S1}O4Q1NO3S1~!yV&!s{D1S!#uK7!#rU'!#w;$20!#n~,21O2S22!t:'23!vX,!ug1!#oK$S24!v$4hO3O3!#3>'!ts2iQ!u5;iQ!t;-!s}6i!s}%Q1?fifhfgfffefdfcO7f0!ss4k!t5<l!t5Bl!t5'!sa5m!saBmO3O3Q1?fmflfkfj!tv%!tn8o!sqBpO3O3g00W<S25!zk-ofpfn!#q]Eop,1mfp!#hg+S26!uI$!#`j0pO4S2!#i'$QQ1PfpO2S28!s6$R!s6$!#R>+S29!#3v+p!#Ke&S2:!s<0!#E^$S2;!s<-!#@%'S2<!sS0!#:x$S2=!sS0!{`0!#6A4!vz$O7S2>O4S2?!sw0!~x0j!~x9S2@!~{2!u{$AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2f;Q25Q26Q2Jp,7L_trans!wE+r!wG&s!wI,fbp,6L_mono!x8$rfo!sE-KQ1NQ1Lg00WWS2KO1f:g00XlS2L!~'$JQ1;g00YJS2Mf0Q1CO2i211zpB0121g00YfS2N!~E'!~6&O!#~%&!s%$!~E%S2!$&>$2QO2S2Rg00ZNS2Sg00ZjS2TQ2OO2S2UQ2MQ2TQ2QO2Q2SQ2Tg00[HS2VQ2O!s<$S2WO2!#7B$S2X!s/'Y!s^'!sl$Zg00[eS2[g00\AS2\!sc%f1O3pB0000i222Ha!u:$2S2]Q2ZQ2[!si'!t-+pB1!sF$^Q2NQ!uK&2Q2PO1S2_O1S2`O2S2aQ!u+,`!u+'Q!u#&!sH$b!u#,c!s/'d!tB'!tj%`!tj,!td'e!td1b!td3ff1g00\eS2gg00]?g00]e!uz'O2Q2UeS2hO1S2iQ2cf4Q!s3%jQ2X!xH$Lg00^FS2kO1Q19Q2kO1g00_2S2lQ1;f1O2S2mg00_PS2nQ1;!sE%nS2og00`RS2p!s;'a=S2qg00a\S2rQ2rg00b<S2sg00b\S2t!yY%cGS2u!s1&jS2v!tS$3O2S2wg00dMS2!#95$!{O$yO3S2zg00e0S2{Q2wO4g00eWS2|O7g00f7Q!tN&Q2sO2S2}g00fYf0f2Q2gQ1>g00gKS2~O2g00gk!s8%hEf0f!v:$~O3dg00i1Q1;Q2Tf1O3O4S30i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!wz$6!sr$MQ1Af0!u=%31f0!w}$126!|K%1i277__arith!si$7i287__sat67!s7$8i29!s7&5!s7$9i2:!s7&4!s7$:!s=';!s=&6!s7$;!se%Q1BQ16Q1KO2S32g00iPS33O6!w@%k?Q1LQ!~F$0O2f0i2<1H!u4$<i2=1x!s1$=O<O!#3l$7Q2Ig00lX!#7c/sfpf^g00n6!#=/3Q1C!sN$!#3h%KOg00oT!#@E6qO3Q24!sr$9f0O7Q17!v[$C!u7%f0O2S34O2p,7L_abov!#AJ$tfqfufr!#4g$f1f<Q!#4W,Q!#4R$!sf$2O2O2!#4T$S35Q2RQ2YQ2]Q2^Q2aQ2dQ2eQ2fQ!|'$Q!{|,;!v>$!{z0111S3!xK%!|$$2O2S37f!s@$OS38!zE$O4S39Q!|7+11mS3:!zb,qQ!|$$Q2sQ2o!s=9t!t0$wQ2{Q!|'&!#6O%2S3;O4Q!{`%12QS3<Q2rO1!spBzQ2{Q!s`+S3=O8Q2}Q30!{B%!{6%!{,%!z}%i2>4__x!vS%>!v+&2Mf0f1O2!{?&1!{?$!uy%>!#4>,6!s+$>!wD+8O2Q1Cf7O!t6%!{A&!zw%!{'/!zx032Q33O6g0133S3?O;i2?2H!zR%?!zX&:O7!zX$8Q2Hp,4L_mi!#@-9f;O8!sQ$9Q2Gp,5L_stk!sR?!#?`/32O4g013OQ1;Q32!v+$!sF$r!sW%0O4!ys%f0Q1J!u-$!sG&q!#@I+f0i2@1X!uU$@!s+%!t`$:Q2Fg013kQ1Pfs!#@c&fRQ17Q1@!w1$JQ34!#9C$34Q1AQ1Jg015LS3@g015lS3AQ1]O1O1S3B!#X=$!|7M35g017H!t9,!wz%!z$$CO2S3D!tF$C!tF%Q3@!$?-T!s%~!s%@iO1!s$AS3E!s95FO1!s$aS3GO1S3HO2S3IO2S3J!#I?$!vh21^Q1HO1S3KO2S3LO!|U$Mg017oQ3DQ3J!sW4;f!#>N$=Q3KO1S3NO2S3OO2g018XS3PQ3DO1g0196S3Q!}i'S!s^/!s4$!{'$PQ2Sf1f0O2O1i2A1y!sH$A!t-'CQ3CQ2g!sQ$CO2Q3IQ3Og019[S3R!#5r&!s%/A!t5/!s1:A!tb'gQ1;g01:!s7&g01:dQ1A!t^&4O2i2B1m!s]$Bi2C1n!s1$CS3S!u~$J!th&1JO2Q3HQ3Ng01;HS3Tg01;mS3U!tg,3@!zq$!t_83U!uY'@f0O1!#8p%=S3VQ3GQ3K!sD'KO2O<OBO<O6f0O4Q3M!#98Fp-0!tU'!#9;0Q!#8j+Q!#8e8g01<L!#7u73=g01=0!sB7f4O6O7Q!#8^&!#81D!s+$>i2D4__p!#@D$D!u'-!~n$31f1!#81$Q!#816!s+$Df0!yo$BQ16f9O2S3WQ3LO2Q3W!#8E$4!#8ELi2E3Hx!u%%E!#8R&Q3?O;!tn$!#8G%g01=T!#6&&3BO4e!#8W%;Q2Eg01>oS3X!#?H1!#O|$fsfpg01@NS3Y!sG2p,1SQ22!sN$AQ1b!yQ$AQ1c!~4$2S3Zf1!#>xK!x`22m!x`+!#>0Fu!s2'!#G'$aO2O3S3[!#=T%!xDAQ!#A0'Af0!sb$S3\!#EN+p,1SO1!wWMg01B2S3]!#>1$!v5'EO1S3^O2S3_Q22!#>O&!vY$^Q1GO1S3`O2S3a!sD%!#4<+M!#4</M!}['PQ2M!#4<&!sC$!#47%S3bQ3_Q3aQ!#3|^3S!th$b!#3=&bO2Q3^Q3`Q3TQ!#33KVQ3EQ3`!~s'`!~s%Q22!s%$!s;$22O2S3cO<!y>~!y>%!y8$3[!y8&!t[$3!yQ621!yQ%d!yQN!vP$\!sz$!yZ%2!{d$e!yZ]O4Q2MQ3Z!v>$eO:f9fNO:!}g$<Q2DQ!}b4!#ZJ%!~@$!}^;!#b6-!}`&d!}`'f!}`~!}`1w!vwHS3!y5%Mf0!#Oj+S3h!viUQ!}@'!un+FO1S3iO2S3j!}A,b!}-C3bQ3j!~+$!|f`!#^V$1S!{f%!uC$2Q3iQ1a!|iSFQ1a!}V'a!|i0!|^~!|^+3[Q2{Q!|5Q3\Q!{{ff!{{-J!{{&=Q2C!{{5!#c0$!{z@!sI$AQ1h!{x'j!{x'k!#:Z~!#:Z>g!#4/$l!#:ZVgO2S3m!w%]!|;+!v0&1iO1S3nO2S3o!#:U/hQ1^Q1`O1S3pO2S3q!|MGoQ3q!#:5chQ1h!{]'hO2Q3nQ3p!|JR1iQ3p!#:5&p!|J~!|J9!#:&%l!#:&&p!#:&&!#9lTm!sd$!|egk!|e-F!|e&?Q2B!#9b6!#lY-2>!|o;!#m#/}!s62!#v%1!}4%2>!}4'rf!#\bH3gQ!#8c$!ss-O1S3s!uvM!#8o,!t`21W!s%~!s%~!s%~!s%~!s%A3G!#V12tO1!s$~!s$~!s$eS3uO1S3vO2S3wQ1}!#7>%u!s1%!#7'@wQ1u!#@Rc!|7-!~l2g!$%L2O2Q3vQ1t!#@mRuQ1t!#86&t!#7I%1}Q1}!s;'}O2S3x!#7T~!#7T-!#=6+t!#=6$y!#=R6y!sB%z!#7mPf0!s|$S3{!s3&yO2S3|!#7y&Q!#4|N!#7t%r!v>$!#7t$B!#7t%@Q2AQ1>!#|e%t!#|e10!$0_:!sT$r!sT$rO4i2F3GDk!th$Ffj!sE&s!sE$pO4!#8|3!s_%pftfq!#8r3r!#8r2!sR$AQ1o!#Bl&p!{V$2S3}f6!#Bl~!#Bl<n!x@%~!#BlVnO2S40!x5XS41!#Bj,!v-%tO1S42O2S43!~R,!$k{$!#~m,1!#ed'S44O2S45!~tF43Q45!#BycoQ1o!}T'oO2Q42Q44!~VStQ44!sk&44!~V0!~K~!~K23~!xm&!tP$!#By$!~2RQ40!sd$Q!}~\S46!wd$}!~%+:f0O:!t6$F!}-0q!}-<q!}-Zq!}-&47f6Q41Q!tY%47!tY7i2G1bn0112G01020101f>O1g01B]fq!$1#-sfpf=!#DXD!sY%f5!~O~!~O-3y!~9Q3{!x>X!#T>~!zq'!zdS40!z\\:f9!uHf!#}yW!#`5$TO2S48g01DMS49!#\E,!#}tG48!xi0!#lfB!t@$SQ2Tf0!#6u$2T!#}d%t!$%]$!#lT+!#KR1p,2P0O2!vxM!vt=!$5Z'5O1S4:O2!$5O+!s4%!$5O,4:O2S4;!ti'S4<!s/%!$5L/4:!$5L2!$5I/!se,!uP$2Q2iQ4<!xF$cf7Q2hO1!$'|,;Q1TQ2kg01E4g01E`S4=!#tW$FIS4!$%E$ZO2Q!s<$Q!s7&Y!s73WQ1XO1O2!s6'XO2O3!$AI$1G2O2!yc'O3!#ry+!wd$!s+&!$+{$f3!$,A%3O2O4f!sJ+7f3!sI'O4O4!zEa!$,:$EO2S4?!#>w,!s=%_O2S4@Q2yO3!zV3!t;W4@Q49g01G^S4AQ!{k,OO2S4BQ11Q2_O1!t:i3zQ2{Q4?!|^P!#4+$!tj%4BQ16!tZ+O8O8!#vUJH4__x3!s4$HQ!yn+2Mf1Q1Af2Q1I!$<H$Sf3Q2b!$/{'2Q1yO2f3!s7+3Q1nO2!{#1!s+/!#w30Hf0!$65$lo!#LG2LOSPp,3SPBp,3PLOO!$89$7i2I!$8J%!}r%I!~8Gi2J!s[&!sO%J!sa%O;O4!s$7Q1?fpfofn!$Jt&O7ei2K4INCO!vA$Ki2L4OWS'!s4$L!#rk$n20010!s#$12!s/&!sF$<i2M3OWP!s3$M!sS=i2N1a!th$Ni2O3KP!t,%Oi2P3FR!s3%Pi2Q4ENV!s4%Qi2R3INC!s3$Ri2S3AGk!s3$S!s+$F!t;21!th5T3GA!sY%T!sS+1!sS;U3ZR!sS%U!sS'1!sS<V3ZH!sS%V!t$EW3ZS!sS%W!sSEX4FRC!sT%X!tVEY4STK!sT%Y!t&EZ3MI!sS%Z!sSE[3KX!sS%[!sSE\3F!v[&\!sSE]4ENV!sT%]!sTE^2df!s2$^i2_2p!$@e$_i2`2p!z4%`i2a2pW!s2$ai2b3Ok!yX%bi2c3s!s3&ci2d3m!s3&di2e2O!tQ%ei2f2s!s2%fi2g2m!s2%go").
Qed.

(** a write confined to [W] misses the kept intervals *)
Definition seg_ok (W : list (Z * Z)) : Prop :=
  Forall (fun iv => (S + 48 <= fst iv /\ snd iv <= S + 88) \/ (addr P <= fst iv /\ snd iv <= addr P + 212)
                    \/ (addr P + 5881 <= fst iv /\ snd iv <= addr P + 5968)) W.

Lemma seg_sub : forall W Ok, seg_ok W -> incl (fp_of addr OP) (fp_of addr Ok) ->
  sub_fp W ((lo, bv_unsigned spi) :: fp_of addr Ok).
Proof using LOSP PLO OWS.
  intros W Ok SW INC. destruct (owned_OP Ok INC) as (OWP & OWS' & _).
  unfold owned_in in OWP, OWS'. apply Forall_cons_iff in OWP, OWS'.
  destruct OWP as [(a1 & b1 & H1 & A1 & B1) _]. destruct OWS' as [(a2 & b2 & H2 & A2 & B2) _]. cbn [fst snd] in *.
  apply sub_fp_of_in'. refine (Forall_impl _ _ SW). intros [x y] [Hs|[Hp|Hp]]; cbn [fst snd] in *.
  - exists (a2, b2). split; [right; exact H2| cbn; lia].
  - exists (a1, b1). split; [right; exact H1| cbn; lia].
  - exists (a1, b1). split; [right; exact H1| cbn; lia].
Qed.

Lemma seg_disj : forall W, seg_ok W -> disj_all W Kx.
Proof using LOSP PFR PSEP PLO SEPS DJS KO sp lo O.
  intros W SW. unfold disj_all, kx_off in *. rewrite Forall_forall in KO, DJS |- *. intros [a b] Hin.
  specialize (DJS _ Hin). cbn [fst snd disjoint_from] in DJS. destruct DJS as [DS _].
  apply disjoint_from_forall'. refine (Forall_impl _ _ SW). intros [x y] Hxy. cbn [fst snd] in *.
  destruct (KO _ Hin) as [OW|AB]; cbn [fst] in *.
  - unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(a' & b' & Hin' & H1 & H2) _]. cbn [fst snd] in H1, H2.
    rewrite Forall_forall in PFR. specialize (PFR _ Hin'). cbn [fst snd] in PFR. lia.
  - lia.
Qed.

Definition seg_ok5 (W : list (Z * Z)) : Prop :=
  Forall (fun iv => (S + 48 <= fst iv /\ snd iv <= S + 88) \/ (addr P <= fst iv /\ snd iv <= addr P + 5968)) W.

Lemma seg_sub5 : forall W Ok, seg_ok5 W -> incl (fp_of addr OP) (fp_of addr Ok) ->
  sub_fp W ((lo, bv_unsigned spi) :: fp_of addr Ok).
Proof using LOSP PLO OWS.
  intros W Ok SW INC. destruct (owned_OP Ok INC) as (OWP & OWS' & _).
  unfold owned_in in OWP, OWS'. apply Forall_cons_iff in OWP, OWS'.
  destruct OWP as [(a1 & b1 & H1 & A1 & B1) _]. destruct OWS' as [(a2 & b2 & H2 & A2 & B2) _]. cbn [fst snd] in *.
  apply sub_fp_of_in'. refine (Forall_impl _ _ SW). intros [x y] [Hs|Hp]; cbn [fst snd] in *.
  - exists (a2, b2). split; [right; exact H2| cbn; lia].
  - exists (a1, b1). split; [right; exact H1| cbn; lia].
Qed.

Lemma seg_disj5 : forall W, seg_ok5 W -> disj_all W Kx.
Proof using LOSP PFR PSEP PLO SEPS DJS KO sp lo O.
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
  munch W mk mk' -> wmono usegs mk mk' -> mem_inv usegs mk' ->
  stk usegs mk' lo (bv_unsigned sp + -80) -> rw_cells usegs mk' (bv_unsigned sp + -80) FRC ->
  rw_cells usegs mk' (S + 48) (dinit_priv2 (addr P)) -> rw_cells usegs mk' (addr P) (dinit_A S jks 0%N cs0 pW' pP' pH') ->
  rw_cells usegs mk' (addr P + 5881) (if df' then dinit_D1 jks 0%N cs0 else dinit_D0 jks 0%N cs0) ->
  carry mk' sk Ok pW' pP' pH' df'.
Proof using LOSP SPB PFR PSEP PLO P0 SEPS S0 OWS DJS KO L_mono L_trans L_own.
  ltac2:(KReplay.run1z (kr_t_UW_DInit2Call ()) [] "#&1zp%1p%2p%3p%4p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;Q10Q11Q!sG%S19O1S1:pB1!t7$;p,2Stg002]S1<g003=S1=p,3ptrg003]S1>O2S1?O1Q1;Q18!s%%g004;S1@!s7+Q1@Q1<Q1=Q1>Q!sY%AO1g004[S1Bf<f;f:f8f7f6f5O7g006JS1Cp,3envp,1cf<f=f;g006eQ17g007KS1Dg007hS1EQ17p,2spO2S1Fg008R!v'290S1G!s4$!v1&HO1S1I!v1%O1S1JO2S1KO2S1Lp,2tpp,2loO7Q1Cp,5framep,1cp,1sf<p,1mf=!t?$g009US1MQ1AO1S1N!sX$g00:5S1Og00;QS1Pp,2Kx!s[%O4!sF%<hS1QQ1Pf=O2!s8%>?S1R!s8$!tI$Q1K!sR'?TS1S!s@$Q1Kg00@mS1Tg00AMS1Ug00BeS1Vg00D=S1WQ!s%7g00D\S1X!ua%YO1S1Z!s2%[O1S1\O1S1]O1S1^p,5junkFO2Q1TQ!t,$E;S1_p,2s7O1!s;%Q!s6%6!s625!s624!s623!s622!s621!s620!s61raO1Q1MQ1UO1O3!s$5S1`!vP$Q!vK+Dp,1Sg00FSS1a!|/1G!xw+b!s,%c!s,%dO2S1eg00G1p,4addrp,1P!sB%f!t,0!t&&HTp,2nip,2aip,2tip,2nop,2aop,2top,2p1p,2p2O8S1g!tp7Q!tk0GQ!zZ%hO1S1i!tH%jO1S1kO2S1l!v0'VQ!xZ:!s%=^!{T'!s$;S1mp,5jrestO2!w1,S1n!up2!v7-g00IlS1op,1Sp,3jksg00KKS1pg00KiS1qf9f8f7O7!uq5!sm-!uz$G!uz-!s%/i!ty7rO2S1s!#3]&UO1f6g00MB!tS%Q1pQ1qO3S1tg00Nb!s<3ui204dfinn01120000!s'$O4g00PBS1v!to8!tl+!s+%b!t`1wO2S1xQ1sp,2mzf=O4O2!s$5g00Q\S1yQ1Ag00R5S1z!#6L$!t=&!xO$?g00SKS1{!sA%Q1>p,1PQ!{+6!s+/h!vF5O1S1|O4p,1O!|2%}Q!t>2f<O3O3g01HAS1~f3O1g01J1S20f4f@f=!sB$KHS21Q1PfAf>O3Q!#4i$?O2Q!#4a$@!#4a+S22!xR&AQ1KQ1`O4S23!s9&BQ1eQ!|V%!s6$C!w%2!y\-!wq%f>f=f<!yR%!sX$DQ!xb1<Q1tQ1ui213df'!x;$1!x;,Q1BfEfGfFf@f?f>f=O7!#:v$!s+Yf0!#:-,>f?f=Q!#8|D?p,1m!v@$spQ!#8o%Q1OQ!#8e-@!|&&!vu$@O2Q1CQ22!|=,@!vi'!s90!vi'!s9+!#3S$g!sM2lQ!}v1@!w;D<f;f:!}g1@!w>29!w>%!|L3Q1vQ!{i-@!{i9!vE7@!v#$A!vE@A!vE/A!vE%!z?%A!#;z/Q23!u0,A!vG5A!vG6A!vG5A!vGD=f<f;!vG1A!vG2:!vGHA!vG7Q1yQ1AQ!}i6@O3O3Q1~f7O1Q20f8fDfAO3Q!}Z%EfB!}Z+C!}Z+D!}Z/!|]'E!}Z,5!s9&F!}Z2G!u|DBfAf@!}Z-H!uy2@!uy-!}S2IfKfJfDfCfBfA!}Se!yj2B!yL$C!yj@D!yj/D!}1&!x>-D!}15D!yh5D!yh6D!yh5D!vjD@f?f>!yh1!#5I2=!yhHD!yh9!uv4E!uv/E!|b/E!|b25!ta,E!ux5E!ux6E!ux5E!uxDAf@f?!ux1E!ux2>!uxHE!ux5!|`=D!|`';!|`%<fHfE!|`+IfF!|`+G!|`+H!|`/6!tz&I!|`,7!s9&J!|`2K!uzDFfEfD!|`-L!uw2D!|`=MfOfNfHfGfFfE!|`c!yC3G!yC/H!|;&6!wo,H!|;5H!yA5H!yA6H!yA5H!vEDDfCfB!yA1!#4&2A!yAHH!yA7!u^'I!{{/I!{{27!tI,I!u`5I!u`6I!u`5I!u`DEfDfC!u`1I!u`2B!u`HI!u`3!{y=H!{y'?!{y%@fLfI!{y+MfJ!{y+KO2S28!v@&L!{|/9!t{&M!{|,:!s9&N!{|2O!u{DJfIfH!{|-P!ux2H!{|=QfSfRfLfKfJfI!{|d28!xj$9!wS,L!{_5L!x}5L!x}6L!x}5L!v$D!~=$!x}1!#3%2E!x}HL!x}5!{P'M!{P2:!t:,M!uQ5M!uQ6M!uQ5M!uQDIfHfG!uQ1M!uQ2F!uQHM!uQ1!{N=L!{N'C!{N%DfPfM!{N+QfN!{N+O!#8I'P!v;/!ts$Q!{H,;!s9&R!{H2S!usDNfMfL!{H-T!up2L!{H=UfWfVfPfOfNfM!#8Fd!u\$O!xq11!}+'!{Q3P!x~5P!x~6P!x~5P!v1D!}j$!x~1!~V3I!x~HP!x~3CQ2;!s{,Q!u:5Q!u:6Q!u:5Q!u:DMfLfK!u:1Q!u:2J!u:HQ!u:/!{8=P!{8'G!{8%HfTfQ!{8+UfR!{8+S!{8+T!{84U!xW,!s6$V!{52W!unDRfQfP!{5-X!uk2P!{5=Yf[fZfTfSfRfQ!{5e!tM$S!zx5T!xd5T!xd6T!xd5T!utD!}B$!xd1!~-3M!xdHT!xd1C!wf,!u23U!u26U!u25U!u2DQfPfO!u21U!u22N!u2HU!u2,!zn=T!zn'K!zn%LfXfU!zn+YfV!zn+W!zn+X!zn4Y!zn2Z!zn2[!ulDVfUfT!zn-\!ui2T!zn=]f_f^fXfWfVfU!znjW!xO5X!xO6X!xO5X!uaD!|h$!xO1!}T3Q!xOHX!xO/!sq'Y!tu6Y!tu5Y!tuDUfTfS!tu1Y!tu2R!tuHY!tu'!zD=X!zD'O!zD%Pf\fY!zD+]fZ!zD+[!zD+\!zD4]!zD2^!zD2_!ujDZfYfX!zD-`!ug2X!zD=afcfbf\f[fZfY!zDj[!x:6\!x:5\!uND!|'$!x:1!|o3U!x:H\!x:,C!w<,!t_3]!t_DYfXfW!t_1]!t_2V!t_H]!t_%!yq=\!yq'S!yq%Tf`f]!yq+af^!yq+_!yq+`!yq4a!yq2b!yq2c!uhD^f]f\!yq-d!ue2\!yq=efgfff`f_f^f]!yqj_!w|5`!u:D!{D$!w|1!|03Y!w|H`!w|'!sm'a!tJD]f\f[!tJ1a!tJ2Z!tJHaO4!yF?`!yF'W!yF%Xfdfa!yF+efb!yF+c!yF+d!yF4e!yF2f!yF2g!ufDbfaf`!yF-h!uc2`!yF=ifkfjfdfcfbfa!yFj!{GE!z\&!wg/!{J3]!wgHd!wg%C!vi,!sk0^!skHeO4!xR=d!xR'[!xR%\fhfe!xR+iff!xR+g!xR+h!xR4i!xR2j!xR2k!vQDffefd!xR-l!ua2d!xR=mfofnfh!~x$e!xRjg!yy>!w0=h!w0?g!w0'^!w0%_fkfh!w0+lfi!w0+j!w0+k!w04l!w02m!w02n!w0Difhfg!w0-o!ua2g!w09g01L_fgQ1T!uV${!$5W$!tn&EQ17Q1LO2S2<O4!uq4qO3O3S2=fsfpg01N=fgfqf8f9O4f7O6Q20Q!sC%O3p,5L_ownp,1cfsftfqfr!#z}/fdf0f7f6O<Q!$6W/s!sP4O7!#qA-fs!su%Q1LQ1NO7!|f$!sf-tfrfs!sf?tftfu!t1$!#q{%BfsfuftfnfmflfkO7!#}//vftfu!sv?wfwfx!sI$!sv$g00W<S2>!si-xfvfw!#}rE!#j4$v!#sg+S2?Q1!#pr3vO4S2@!s?$!y}$vO2S2A!s6$!z'$v!z',S2B!#3|+v!#\B+C!s<0!z7%S2D!s<-!#C,5v!#<N4v!zdDqfpfo!#6A0v!zg2n!}JHv!#J8+S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2f1Q2>Q2?Q2Jp,7L_trans!w&,!w+&y!w-,fep,6L_mono!wu&x!sE-LQ1NQ1Mg00WWS2KO1f0g00Xl!|F$KQ1>g00YJS2Lf0Q1FO2i221zpB0122g00YfS2M!$07&!$81$2N!$3d&!s%/!sB&O!s,%!$81$2QO2S2Rg00ZNS2Sg00ZjS2TQ2NO2S2UQ2LQ2TQ2QO2Q2SQ2Tg00[HS2VQ2N!s<$S2WO2!#5g$S2X!s/'Y!s^'!sl$Zg00[eS2[g00\AS2\!sc%f1O3pB0000i232Ha!uG$3S2]Q2ZQ2[!si'!t-+pB1!sF$^Q2MQ!uX&2Q2PO1S2_O1S2`O2S2aQ!u+,`!u+'Q!u#&!sH$b!u#,c!s/'d!tB'!tj%`!tj,!td'e!td1b!td3ff1g00\eS2gg00]?g00]e!uz'O2Q2UeS2hO1S2iQ2cf4Q!s3%jQ2X!xU$Mg00^FS2kO1Q1<Q2kO1g00_2S2lQ1>f1O2S2mg00_PS2nQ1>!sE%nS2og00`RS2p!s;'a=S2qg00a\S2rQ2rg00b<S2sg00b\S2t!yf%cGS2u!s1&jS2v!tS$3O2S2wg00dMS2x!s9$JO2S2yO3g00e0S2zQ2wO4g00eWS2{O7g00f7Q!tK&Q2sO2S2|g00fYf0f2Q2gQ1@g00gKS2}O2g00gkS2~!s;%hEf0f!v:$}O3dg00i1Q1>Q2Tf1O3O4S30i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wz$7!sr$LQ1Df0!u=$f0!wz$127!|U%1i287__arith!sf$8i297__sat67!s7$9i2:!s7&5!s7$:i2;!s7&4!s7$;!s='<!s=&6!s7$<!se%Q2<g00iPO6!w/%k?Q1MQ!~?%O2f0i2=1H!t{$=i2>1x!s1$>O<O;Q2>Q2@Q2Ig00lX!#7A/yfvfag01OnQ1Pfm!s?$!s;$=f<g01QOfmf>O2O8O7!sl$AQ2Hf!sw%BQ2Gf:!s1$CQ2Ff9!s1$DQ2Ef8!#=:$g01SAS31!vW&!tv$S32Q1eO2!s:$lf1O2O2S33Q!sL+2f1O2!#7L/!sS&!$+k2|O2S34f!#6_$35g01S[S36fqf3f2g01UVS37Q1AQ1AQ31Q1C!sl$eg01V6S3!tq&f0O3S39!t1$g01VSS3:!s@/;Q1l!}$$!sh'!tS1!s`&Q3;Q1xO2S3<!#G\$2LQ1s!sD/3!#8Z+3=i2?2iv!wf$?S3>!to&!uu%4f3O2!s`-f!s_$i2@2j!sX%@!uI$!$Om%Q3=!sa,6f5O2Q!uP+1O3S3?!sn&:!s;/@f6O2!#3y&f0!sq'!vB,!sk+!#BM'!x'$4S3AO3S3B!s{1Q!s<%C!vIB!s\'C!vI$!vF0!sA,!vF/DQ2RQ2YQ2]Q2^Q2aQ2dQ2eQ2fQ2iQ2cQ!#5E+!s%8TQ2kg01E4S3Eg01E`S3F!zS%FIS3G!sJ$]O2S3HQ!s?$Q!s:&\O2S3I!s4'XO2S3J!$Ci%G2S3KO2S3L!t,%Q!s/?E!s}1^O2S3M!s:'!t-+WQ1XO1O2S3NO3O3Q!t-%O!sk'!s/b!t[5M!td1[O2S3P!s:1ZO2S3QQ3NO3S3R!td+!u`F!uU/RO3S3S!uH+T!sS4!w=+PQ!w#%!sP&U!s}=PQ!vD0V!sP'!t'+V!s/4U!s/-MQ2k!$RZ8!s$?!#</+111S3W!tX$!s+-!#<A$6O2S3Xf4g011OS3YQ1>O1O4f2!sL08O2f8Q!sD+O4f1!sr67!sL1f3!s>&5O2S3ZO4O4Q!#=L'11mS3[!#;z+qQ2r!s%$sg01W0S3\!sB:<LS3]!sB7Q2o!s=9t!tp$u!s+$v!s+$OO2S3^Q!#=s%dO2S3_O3S3`Q2z!sJ&!#DY&2S3aO4Q2{O7!t/B!s]%4O2S3b!sn$!t@$!t5,kO2S3cO3S3d!sw&O7Q!u]9Q!uXX!tO%IO2S3eQ2zQ!u/J!t|0e!t|'wO2S3fO3!ty-!w<\!s|,rO2S3gO3!tmd|O2S3hO3S3i!tp+O7O7g012QS3jQ2rO1Q!yw9!w;;!yVGw!w,'2!y5+kO3S3l!uH$e!uHIiQ!#Dp%!vy+!t~u!t`&`!t`Id!t`R!zGG!~T$m!x',!|f,4!#AR$y!yt+!uwx!w+$3^!}sI!}b2!$Yf0!#P;$!$YM%3nO2S3o!{&&e!vQi!t{&m!v-4!xh]!|lP!xh,O8!s$,Q2|Q30!#K=$!#K1$!#K$$!#Jx$i2A4__x2!s4$Ai2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x!sl%Ei2F4__x7!s4$Fi2G4__x8!s4$!#=l$!s%7!#Cy+Df4Q1dO2!#MX$Lf3!s9&k!#Bk$!sP+f7!sH07Q1wO2!#CT-!s:$r!so27Q1|!#C^&!ss%!#J0&2O2f8!#IW&f8!sN$!#J3$!#J0-3O2Q1Df6!tq$!sT+6!tm$!#Iw$Q2Lf8Q1Df9Q1J!se1;!s{%!t4/3nO2f;!sq-<!sJ%:!s^/6!#<v$!t&%9!#GY-!s+D127!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0!#LG1Fp,2lop,1Sf8f9f?f@f7f=f>p,4LOSPp,4PSEPp,3PLOO>!#P{$!#P1$!#PN$!#PZ-!#PO/!uQ+9!uM$!#I[42f1O4S3pO3S3q!#I[2!s<$rf9O2O2ei2H3Hxy!yv$Hi2I1!s1%I!#Q'$!#OQ$i2J1pn200112J010121122122i2K1!#Z?$KfqfBO6O4i2L2H!{i%Li2M2H!#S}$Mi2N1n!s1$Ni2O1A!s1$O!ta'3Q35g01WT!#O[$O3!wN4N!s+$OQ2>!#`Z%w!#a^5w!#a^&S3s!s<-!#aaCrfqfpO7O4S3t!st0!#ad/o!#ad8S3u!#ag1wO4S3vO2S3wO2S3xO2g01Y3S3yQ1Pfnfz!u3+fNf>f=f0p,1Sg015LS3zg015lS3{Q1g!#6^$|g01B2S3}!xf+!sd$3z!$o]Q!s%>mO1!s$QS3~O1S40O2S41Q1eO2S4!}:%lp,1SO2S43!}:,e!sH&4Q43!v'$ZWS45Q42Q43Q!s<$g0196S46!y#&2LQ1>f!#_L$!s4&!#OX$8XS47Q2L!zW%O1!zk/S48Q!t[$g019[S49!#6#51D!t#/!s1:D!tT'g!tC%:A!tN+:dQ32O4O2i2P1m!sW$P!{<%S4:!yn%1S!s_%!u~%Q40Q1dg01;HS4;g01;mS4<!t_,3z!x7$!tW84<!sp%Q3zf0O1O2!u^'=Q3~Q1d!sD&1dO2O<OBS4>!w1%!s>'!w:$?O<Q47Q43O1O6!#T7K!#Mx$!#MH&Q2m!#Ko&!#DZ`3_O3S4@Q2zQ4@!#?oM2wQ3cO3S4A!#Bv2!#=$?!vZ$!#6&&0!#LG$4BQ4B!#8~'0!#KM$4C!ye$!#a?'!x&$1!#78LO4!}R2|O2S4D!#^_$43O2eQ!}u+4!$|?12S4EQ2LQ34!|H'F!|H-!sR4GQ!sF$45Q4EQ4FQ!s7$Q!|H=!{{'Q4>!sr0!#5k0!zp&!t:2H!yR&F!yRP!yU5!#Rr-2O2S4If1!#Ru+S4J!yt,!#Kgr3kQ3hO3S4K!yP0S4L!z6K!#FX&k!z3+S4M!#Eg_!{g%!sw+Q4LO7!#E3B!s+$!#46%!#BV,!#@}$0!{6-3n!#BW&S4N!sP0!#DD+Q1Df2!#PB$4O!sS%!#A%4!#@]1!#53$4PSEPO3S4P!|'V4D!#g524FO2eO4O:Q2>Q3sQ3xQ!#;k,!#=d$fJ!#;j$Q1lQ3zQ3{Q1nO1O1S4Q!|c,1D!sE&1mO1S4RO2S4S!#5X%T!sG$lQ1lO2S4U!#DI,!s<$aQ1cO1S4VO2S4W!sZ&XQ!sO$45Q4TQ4UQ!s7$!|tBSQ4WQ!#9l^4:!tu%!#7f&lO2Q4RQ4VQ4;Q!#9'K=Q1mQ4V!sk&4V!#8k&Y!#8k%!#8`'U!#8`~!#8`G4A!#Pn%!tt$3S4Z!#8hM!#8Z$4A!#8ZUQ4C!tA$!#8X'4CQ4C!#8OiQ1lQ4QO2S4[!#8N%U!#8N0S!#6f3\Q2LQ34!z`&]!z`+4W!sQ4^Q!sF$45Q4\Q4]Q!s7$!zWHY!#8M=!#88']!#88a!#7qD!#6:bZ!#6:0!sSAK!y92!#6dO!#6=,!#6@%kO2S4_!yQ$!#6H&4OQ4_!#6?8Q!#5{X[!#5{3]!#5{-tQ3wf8!s1$uQ3vf!{?$!#Tb%x!#8X$Sf0Q1sO2O2fC!#GO$!sG$~Q1:f|g01[?S4`f1O1O1p,2mzQ!s4'O3g01\QS4a!sT%g01\jS4b!#y`$!sO,3Q3jQ19O1S4cO3O1Q!sW'Q!sR$f}Q4`f2!sO$!sG%!v;%!tV/!sI+!tQ,!s4$O3!ss2!sE0!sv'!t?3~Q4`f3!t?4!t=,{!sG'!t=,3!t=A3!t=>|Q4`f4!uV6f0!sN%p+01@!sK'!tA,4!tAA5!tA=p+01BQ4`f6!tD4g01]gfu!sH$f~Q1x!%>A,!%>G-j!#O$14dfEfD!#8Nf!#dAVx!s+$TO2S4eg01DMS4f!#B}+!#3%'!~=Ae!#d{,wQ3fO3S4g!~K'8!#8^D2SQ2T!#At&2T!~D&wO2S4h!~01!#AC32P0O2!~=M!w,=!$3{'6O1S4iO2!$3p+!s4%!$3p,4iO2S4j!$3p'4k!{N&!$3m-4i!$3m2!$3j/!se,!uP$3Q2iQ4k!xW$cf7Q2hO1!#||0!#wj1Q!#yZ0YO2!s7'N!#xM%!#y]'!#wM&!#I~1!s+&!#Iu$!#uj'3O2!#vD,4If3!#v]-!z'a!#k/$HO2S4l!#kF3bO2S4m!#kDN!zSAmQ4fg01G^S4nQ!{Q,NO2S4oQ11Q2_O1!t:i!{a,hO3S4pQ2zQ4l!|RP!#Bg%g!#Bg&d!#Bg$q!sq$!u6$4oQ17!#uN+!#j#E!#<4$!s+$BQ!y_+2Lf1!#K?%!#fW$2Sf3Q2b!#<6&f3!#Kb&Q1Df3!}>$!t^$!zq1!#eu=f0!#eJ+!#@y0!#eE$3SPB!#eD%!$6O$8i2Q!$6`%!}v%Q!~&Gi2R!s[&!~Y%R!sa%Q36fuQ1xQ4dQ!$3v$!$200!sA%O2S4r!$25$3<!#Zp%!$2$94rQ!$1m'@!$0:%!uq%!$1a+!#7fGp-0p-0!wP,!~:<P!~C-!$'P+!sM-S!~82!~:;!s+%Xf6!$%3,2!~G&4!~G0!~e,!$%G0!#U`Q!#|z\4mQ3_!#U91!s^A3a!#3J+4mQ3c!#~S/!tnOg01=0S4s!sB7f8O6!tVG!#;7'S4t!$#{_2wQ3gO3S4u!#WD1!tm99O6!$#H$!#x6`^!vj,3m!#{I~!wt$!#5x$m!xUH!xO,!#[H%!#~Mj!tT%!#|w+!#L}_q!ws2t!#zP+!#7KL!s+$C!s+$D!s+$Ei2S4__p!#j~$Si2T4__p!#4\$T!#3U;!#y|-3!#\^$!$C:$f2!s9&!#y|/f6!sA+0!#BT%vO!#yx/0!$/G$4wf1O2f7O!#xp'5Q!#y,$!#xp-4Of5!#]t'5!#^F$!sW'!tM&|!sl%!#O=/4!tI&!#7C$!si&f6Q4xO!#xv@!#xjHS!s+$Tf0!#zw$34!t-$!#:>/f9O2!#x{2!sG17!#y$7!#:,$!#y$N4rQ!#x]'r!#9H%e!xC$!$JN$!#xD/!#x?8U2a!#E+$UfufFO6O4O:!#uU%4r!#KJ%O4f0f7!#VD~!#5=W4g!|:0S4y!#4JAkQ4fQ4u!~T6!tL9!swJq!sw+!#W5O!{|%4v!|b%Sf1Q4w!|=-4h!#W9$S!|`$Q4h!#CR$!#fY9f!#l[0f=O3!ydM!#Tv,!#RG'7O1O1p+01C!s4+!#RG4!sE/!#RG=AQ4`f8!#V=>!sL0!tE$D!s4+!tE8D!sy3!#Sf:9!#VC<!sJ0!#U'+9!#U'@9!tCA!v-$:!#VIA!sK+!ua$F!s4+!ua8GQ4`f;!tDAEQ4`f<!ua52>!tC,!sJ+1S4z!uE+!s7&{!ug=!s}/S4|!tL6!u7$=O!#Wo5_I!sO$zp+01H!t=+Q4{f1f7O6Q4|f1f7f0O1O1i2V1X!|0$VO4i2W2W'!s4$Wi2X2E!s2%X!#4y'11000!#4y$0!s#$!{1$Ui2Y2AW!s2$Yi2Z2W!#;8$Zi2[1E!s1$[!siC!sL$!$7M$KQ3veO4!s$%i2\2D!t%%\!s:'!s$%Q1Bfvfxfw!$h2$fnO7ei2]3FR!u+%]i2^4ENV!s4%^!tO20!tO2Ki2_3MUO!s3$_i2`3GD!s`%`i2a3GA!s3%ai2b3ZS!s3%bi2c4FRC!s4%ci2d4STK!s4%di2e3MI!s3%ei2f2WM!s2$fi2g2M!uf%gi2h2SW!s2$hi2i3IN!#>~$ii2j3AGk!s3$ji2k3GD!s3%k!#9M,!vg4!$]C$l3GA!sS%l!w<?!sS%m3ZR!sS%m!sS'1!sS<n3ZH!sS%n!t$Eo3ZS!sS%o!sSEp4FRC!sT%p!tVEq4STK!sT%q!t&Er3MI!sS%r!sSEs3KX!sS%s!sSEt3F!v[&t!sSEu4ENV!sT%u!sTEv1!y,%!$]<$1i2w3pH!yd%wi2x3pP!s3%xi2y3p!}k&yi2z2df!s2$zi2{2p!#?x${i2|2p!$01$|i2}2p!t'%}i2~3mk!sc%~i302O!to$30i312s!s2%1i322m!s2%2o").
Qed.

(** the first carry: the state's header written (dinit2_state) after its allocation *)
Lemma carry_init : forall sk mk' W,
  env c sk m1 OP spi tp lo -> frame c s sk m m1 sp [] -> keeps usegs Kx m m1 ->
  rw_cells usegs m1 S (zs_head ni ai ti no ao to p1 p2) -> rw_cells usegs m1 (S + 88) [CB 24 jrest] ->
  seg_ok5 W -> munch W m1 mk' -> wmono usegs m1 mk' -> mem_inv usegs mk' ->
  stk usegs mk' lo (bv_unsigned sp + -80) -> rw_cells usegs mk' (bv_unsigned sp + -80) FRC ->
  rw_cells usegs mk' (S + 48) (dinit_priv2 (addr P)) ->
  rw_cells usegs mk' (addr P) (dinit_A S jks 0%N cs0 (jw jks 96) (jw jks 112) (jw jks 120)) ->
  rw_cells usegs mk' (addr P + 5881) (dinit_D0 jks 0%N cs0) -> agree_on (addr P + 212) (addr P + 5881) mz mk' ->
  carry mk' sk OP (jw jks 96) (jw jks 112) (jw jks 120) false.
Proof using LOSP SPB PFR PSEP PLO P0 SEPS S0 OWS DJS KO L_mono L_trans L_own.
  ltac2:(KReplay.run1z (kr_t_UW_DInit2Call ()) [] "#$Fzp%1p%2p%3p%4p'2p,2Stg0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$%S16O1g002;Q10Q11Q!sA'pB1000g002]S17g003=S18g003]S19Q19O2S1:O1p,3envp,1cf2p,2m1g00@mS1;Q18p,3ptr!sR$g00SKS1<!s9+p,1Pg00FSS1=!t{290S1>!s4$!s++>!s2'!u;&?O1S1@!u;'!s$/S1AO4p,1OO3S1Bg006eQ16g007KS1Cg007hS1DQ16p,2spO2S1Eg008R!vR1!t-$F!sz,GO2S1HO2S1Ip,2tpp,2loO7p,5framep,1cp,1sf3p,1m!u}$!t,$g009US1JQ1:O1S1KO7g00:5S1Lg00;QS1Mp,2Kx!s[+O4g00?TS1NQ!sA$m1p,1Sg00HTp,2nip,2aip,2tip,2nop,2aop,2top,2p1p,2p2O8S1OO4Q!si,Q1Cp,1SQ!w-0@O1S1P!uU'QO2S1RQ1;g00AMS!tA$BeS1Tg00D=S1UQ!s%gg00D\S1V!tD'W!s,%XO1S1YO1S1ZO1S1[!xB5!s$1S1\p,5jrestO2Q1JQ1SO1O3S1]O4g01_gf5O1g01J1S1^f6!uz$f7O3g01KH!v3'f8O3g00<hS1_Q1Mf!za%>?S1`Q1Mf:!xO$Q1H!vh'f;Q1HQ1;Q1SQ1TQ1[p,5junkFO2!s<%g00E;S1ap,2s7O1!sQ'!s6$6!s625!s624!s623!s622!s621!s620!s61raO1!v6,!s$5S1b!uM+<!y48!}'%!|z&c!s,%dO1S1eO1S1fO2S1gg00G1p,4addrp,!yb%S1h!t$+=!sB0g00Ilp,1Sp,3jksg00KKS1ig00KiS1jg01aXS1k!sD%!t['e!x_$2S1lQ!sA3!tv/!ty,m!y</nO2S1o!s`:>Q1mO1S1p!sX+2S1qO7S1r!u8+>!v:$!u;-!si$>!tH1!s%+PO!zj52S1sg00Nb!tQ'iQ1jO3S1t!~H$PBS1u!t38!t0+!s+%c!s|3vQ1sp,2mzf?!{[$c0Q1:g00R5!#6_$!sx&Q1BO3S1w!{C$Q\Q1:Q1wQ1w!{s$L_f@!yM$:Q1<Q19Q19!{\&DQ16Q1IO2S1xO4!sV$S1y!|F%Ag01cNf@Q1Bf:f0O4f9O6Q1^Q!sG+O3p,5L_ownp,1cfC!s=%BQ1BQ!#6<-f@f0f9f8O<g006JS1z!#9A,C!sV5!#6l0fC!t#-IQ1KO7O2Q!sj0DfC!sjBDfD!sj%C!sj'g004[S1{fDfE!sc$lQ1oQ1qg01e@S1|O7f0!t1-F!sL&!t1=GfG!t1%F!t1-W<S1}!sm-HfG!sm5!uC$!#9U1Hp,1m!sx$sp!ss$S1~Q1zQ1LQ!#9A,fGO4S20!s?$_Q1MfGO2S21!s6$`!s6$!#54+S22!s>$!{W$GQ1HQ1bO4S23!s<0gQ1hO4S24!s<-!#3<$OO!s:/Q1RQ1]!s90!{B2r!sV2sQ1tO4Q1uQ!{:-GO4O2!s$%S25O2S26O2S27O2S28O2S29O2S2:O2f1Q1}Q1~Q2:p,7L_trans!vL,!vN%!wF%!vS+fDp,6L_mono!wC&H!sH1IQ1KQ1Jg00WWS2;O1f0g00Xl!|1$HQ19g00YJS2<f0Q1EO2i201zpB0120g00YfS2=!}z'!#4E$2>!#3?&>Q1pO1S2?!s>%@O2S2Ag00ZNS2Bg00ZjS2CQ2>O2S2DQ2<Q2CQ2@O2Q2BQ2Cg00[HS2EQ2>!s<$S2FO2!#C-$S2G!s/'H!s^'!sl$Ig00[eS2Jg00\AS2K!sc%f1O3pB0000i212Ha!u5$1S2LQ2IQ2J!si'!t-+pB1!sF$MQ2=Q!uF&2Q!u>'NO2S2OQ!u%,N!u%'Q!t|&!sH$P!t|,Q!s/'R!t?'!tg%N!tg,!ta'S!ta1P!ta3Tf1g00\eS2Ug00]?g00]e!uw'O2Q2DeS2VO1S2WQ2Qf4Q!s3%XQ2G!x@$Jg00^FS2YO1Q17Q2YO1g00_2S2ZQ19f1O2S2[g00_PS2\Q19!sE%nS2]g00`RS2^!s;'a=S2_g00a\S2`Q2`g00b<S2ag00b\S2b!yQ%cGS2c!s1&jS2d!tS$3O2S2eg00dMS2f!s9$!}k$gO3g00e0S2hQ2eO4g00eWS2iO7g00f7Q!tK&Q2aO2S2jg00fYf0f2Q!v'$4;S2kg00gKS2lO2g00gkQ!s8$hEf0f!v<$lO3dg00i1Q19Q2Cf1O3O4S2mi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!w|$5!sr$<Q1Cf0!u?$f0!w|$125!|B%1i267__arith!sf$6i277__sat67!s7$7i28!s7&5!s7$8i29!s7&4!s7$9!s=':!s=&6!s7$:!se%Q1xg00iPO6!w1%k?Q1JQ!~+%O2f0i2;1H!t{$;i2<1x!s1$<O<O;Q1}Q20Q29g00lXQ!#Hq2fGfCg01OnQ1MfF!sB&!s>%?f>g01e`fFf@O2O8O7!sr$1Q28f=!s1$2Q27f<!s1$3Q26f!t;%4Q25f:!#<p$g01SAS2n!v]&!t|$S2oQ1gO2!s:$Rf1!#5n$pQ!sL+2f1O2!#Bi0!sS%!#?@2AO2S2qf!#6X%rg01S[fJf3f2g01UVQ1:Q1:Q2nQ1z!sf$gg01V6S2s!tk%f0O3S2t!t'$g01VSS2u!s@/vQ1R!}&$!se$!tJ1!s]&Q2vQ2q!#8&&wi2=2iv!wC$=!tI&!uI%4f3O2!s[-f4O2O2i2>2j!sU%>!t{$8!tM%Q2w!sa,6f5O2Q!u&+1O3!sk&u!s8,f6O2!#3O&f0!sk'!un,!se+!#AQ'!wQ$4S2xO3S2y!sx1Q!s<%z!uu?!sY'z!uu+Q2AQ2HQ2LQ2MQ2OQ2RQ2SQ2TQ2WQ2QQ!#4P+!s%8;Q2Yg01E4S2{g01E`S2|!yV%FIS2}!sJ$ZO2S2~Q!s?$Q!s:&XO2S30!s:1WO2S31!s4'VO2S32!#JI$g01G2S33O2S34!tC%Q2{!sd'!t%2YO2S35Q!sb%Q!s[%6!s[&!s/5!sm,!sd%[O2S37!s:&35!s='UQ1VO1O2S38!s}-9!sk3!s`,!uR'31Q38O3S3:!s^+!tQ'!sd'!uI5!tO/!s_-S3;!us<30!uh1<!ti?!u;0=!tU'!t''!s8,!s/+<!s/-JQ2Y!#O88!s$/!#:c+111S3>!tH$!s+-!#:u$6O2f4g011OS3?Q19O1O4f2!sI08O2f8Q!sD+O4f1!so67!sL1f3!s>&5O2O4O4Q!#;z'11mS3@!#:P+_Q2`!s%$ag01W0S3A!sB:<LS3B!sB7Q2]!s=9b!tm$c!s+$!#<N$mO2S3CQ!#<I%fO2S3DO3S3EQ2h!sJ'!#PU%2S3FO4Q2iO7!t/B!s]%4O2S3G!sn$!t@$!t5,QO2S3HO3S3I!sw&O7Q!uAX!t8%FO2S3JQ2hQ!tpJ!te0J!te'AO2S3KO3S3L!te+O7g012QS3MQ2`O1Q!wo9Q!wj9!wNHe!u<'2!w,+NO3S3O!uF$J!uFILQ!#A>%!vl+!t~u!t`&E!t`II!t`R!xVG5O2S3P!x%,!z^,4!#=p$gO3!tl'!uww!w+$3C!{kI!{Z2nO2S3QO3!xD0!v5b!t_&P!uj4!xL]!|NP!xL,O8!s$,Q2jQ2m!#GE$!#G9$!#G0$!#G$$i2?4__x2!s4$?i2@4__x3!s4$@i2A4__x!sP%Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$Di2E4__x8!s4$E!w5$!s%7!#@U+Cf4Q1fO2!#I`$<f3!s9&Q!#?g%!sM$f7!sE07Q1A!#T'&!#B2+1f2O2f8!#E,&f8!sL$!#Ea$!#E^-3O2Q1Cf6!tE$!sT+6!tA$!#EM$Q2<f8Q1Cf!#LQ$!se/;!s{%!t40nO2f;!sq-<!sJ%:!s^/6!#9{$!t&%9!#Ca-!s+D125!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ef0!#Gu1Ep,2lop,1Sf8f9f?f@f7f=f>p,4LOSPp,4PSEPp,3PLOO>!#LW$!#Ke$!#L&$!#L6-!#L'/!uQ+9!uM%!#Ec32f1O4S3R!#FZ2Q3RO3f9O2O2ei2F3Hxy!yD$Fi2G1!s1%G!#LY$!#Jy$i2H1pn200112H010121120120i2I1!#Ul$IfJfDO6O4i2J2H!{7%Ji2K2H!#OS$Ki2L1n!s1$Li2M1A!s1$M!zK'pQ2rg01WT!#K-$O3!wH4L!s+$MQ1}!#[]%H!#\I5H!#\I&S3S!s<-!#\L4S3T!s\0!#\O$S3U!#\R1HO4S3VO2S3WO2S3XO2g01Y3S3Y!#^`&m1!tX+fCf@f?f0!#qD$15LS3Zg015lS3[Q1OO1O1S3\g01B2S3]!x,+!sd$3Z!#p6R!s%=\!#h03!s$BS3^O1S3_O2S3`Q1gO2S3a!tk$Rp,1SO2S3b!|Y,g!sH&cQ3b!v-$ZWS3dQ3aQ3bQ!s<$g0196S3e!xL'<Q19f!#ZI$<!s4%!#KJ$8XS3fQ!y|'O1!z8/S3gQ!t[$g019[S3h!#4r51C!t#/!s1:C!tT'U!tC%:A!tN+:dQ2oO4O2i2N1m!sW$N!za%S3i!#nE$1S!s_%!u~%Q3_Q1fg01;HS3jg01;mS3k!t_,3Z!x7$!tW83k!sp%Q3Zf0O1O2!u^'lQ3^Q1f!sD&1fO2O<OBS3m!w1%!s>'!w:$nO<Q3fQ3bO1O6!#P%K!#J1$!#Ii&Q2[!#H>&!#C1`!#GC$oQ2hQ3o!#>FM2eQ!#Fo$p!#AM2!#;s?!sa$!#5I&0!#Hn%qQ3q!#8E'0!#Gt%r!ye$!#\:'!x&$1!#6WLO4!}R2\O2S3s!#YT$3bO2eQ!}u+3`!#YH1S3tQ2<Q2q!|H'u!|H-!sR4vQ!sF$3dQ3tQ3uQ!s7$Q!|H=!{{'Q3m!sr0!#VE1!zp%!t:2w!yR&u!yRP!yU5!#O>-2O2f1!#O>+S3x!yq,!#J;r3NQ!#KW$y!yM0S3z!z3K!#EH&N!z0+S3{!#DW`o!sw0Q3zO7!#C{B!s+$?!xP'!#Ar'!#@A$0!{3/n!#As&S3|!sP0!#C4+Q1Cf2!#Nl%}!sS%!#@E4!#?y1!#50$4PSEPO3S3~!|$V3s!#b#23uO2eO4O:Q1}Q3SQ3XQ!#;k0!#=1$fB!#;j$Q1RQ3ZQ3[Q1]O1O1S40!|c,1C!sE&1\O1S41O2S42!#5X$43!sG$RQ1RO2S44!#Ch,!s<$=Q1dO1S45O2S46!sZ&7Q!sO$3dQ43Q44Q!s7$!|tA42Q46Q!#9l^3i!tu%!#7f&RO2Q41Q45Q3jQ!#9'KlQ1\Q45!sk&45!#8k%48!#8k%!#8`&44!#8`~!#8`G3p!#OE%!tt$3S49!#8hM!#8Z$3p!#8ZUQ3r!tA$!#8X'3rQ3r!#8OiQ1RQ40O2S4:!#8N$44!#8N/4!#jp2S4;Q2<Q2q!z`&<!z`+46!sQ4=Q!sF$3dQ4;Q4<Q!s7$!zWG48!#8M=!#88&4<!#88b!#7tD!#6=`!y9&N!y9Iy!y92!#6gO!#6@,!#6C%QO2S4>!yQ$!#6K&3}Q4>!#6B8Q!#5~W4:!#5~24<!#5~-TQ3Wf!s1%UQ3Vf9f8O4!s$%i2O2DW!sv$O!s:'!s$%Q1{fGfH!$,P-Q1|O7ei2P3FR'!un$Pi2Q4ENV!s4%Q!#H1$n2111000!#O&$0!s#$!t0$Ii2R3MUO!s3$Ri2S3INC!s3$Si2T3AG!$$I$Ti2U3GD!sz%Ui2V3GA!s3%Vi2W3ZS!s3%Wi2X4FRC!s4%Xi2Y4STK!s4%Yi2Z3MI!s3%Zi2[2WM!s2$[i2\2MU!s2$\i2]2SW!s2$]i2^3ZRk!s3$^i2_3ZH!s3%_i2`3KX!s3%`i2a3F!sM&ai2b4ENV!s4%bi2c1!ss%ci2d3mk!tL%di2e2s!sJ%eo").
Qed.

(** a block's own facts, and its cells (which every carry step keeps) *)
Definition bfresh (r : option ptr) (Ob : list (ptr * Z)) : Prop :=
  match r with
  | None => True
  | Some p => 0 < addr p /\ img_ok (addr p) 65536 /\ addr p + 65536 <= lo /\ addr p mod 16 = 0
              /\ Forall (fun iv => addr p + 65536 <= fst iv \/ snd iv <= addr p) (fp_of addr Ob)
  end.
Definition bcells (mk : mem) (r : option ptr) (jk : list byte) : Prop :=
  match r with None => True | Some p => rw_cells usegs mk (addr p) [CB (Z.to_nat 65536) jk] end.

Lemma bcells_call : forall mk mk' r jk Ok, bcells mk r jk -> incl (fp_of addr (oblk r 65536)) (fp_of addr Ok) ->
  keeps usegs (fp_of addr Ok) mk mk' -> bcells mk' r jk.
Proof using.
  intros mk mk' [p|] jk Ok B INC KP; [| exact I]. cbn [bcells] in *.
  eapply (UW_DEnd.cells_keep addr); [| exact KP| exact B].
  apply (UW_DEnd.owned_in_incl addr [(p, 65536)]); [exact INC|].
  cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. apply (UW_DEnd.owned_in_blk addr). left. reflexivity.
Qed.

Lemma bcells_seg : forall mk mk' r jk Ob W, bcells mk r jk -> bfresh r Ob -> incl (fp_of addr OP) (fp_of addr Ob) ->
  seg_ok W -> munch W mk mk' -> wmono usegs mk mk' -> bcells mk' r jk.
Proof using LOSP PSEP PLO OWS sp.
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
       a0 = wz (addr p) /\ 0 < addr p /\ addr p + 65536 < 2 ^ 63 /\ addr p mod 16 = 0 /\ wr_at usegs m' (addr p) 65536
       /\ (exists bs : list byte, Z.of_nat (length bs) = 65536 /\ bytes_at usegs m' (addr p) bs)
       /\ Forall (fun iv => addr p + 65536 <= fst iv \/ snd iv <= addr p) (fp_of addr Ob)
   end) ->
  a0 = wz (oadr addr r) /\ bfresh lo' r Ob
  /\ (match r with
      | None => True
      | Some p => wr_at usegs m' (addr p) 65536
                  /\ exists bs : list byte, Z.of_nat (length bs) = 65536 /\ bytes_at usegs m' (addr p) bs
      end).
Proof using L_img L_heap.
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
  (match r with None => True | Some p => wr_at usegs m' (addr p) 65536 end) ->
  (match r with None => jw = [] | Some p => zlen jw = 65536 /\ bytes_at usegs m' (addr p) (gz_bytes jw) end) ->
  bcells m' r (gz_bytes jw).
Proof using.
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
  0 < V -> V + 1 <= 0x63000 -> S mod 8 = 0 ->
  env c s m O sp tp lo ->
  rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  cstr usegs m V zlib_version14 -> kx_off addr O sp Kx ->
  lo <= bv_unsigned sp - 80 - cstack_of CMalloc -> lo <= bv_unsigned sp - 112 - cstack_of CFree ->
  lo <= bv_unsigned sp - 192 ->
  0 <= cstack_of CMalloc -> 0 <= cstack_of CFree -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  implM usegs (gd_init2_of (gmalloc gops) (gfree gops) (gfresh gops) level strategy) s
    (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] Kx
       (fun r => match r with inl d => O ++ dblocks d | inr _ => O end) (dinit2_R S ni ai ti no ao to p1 p2 O))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (gzw level) (wz 8) (wz 31) (wz 8) (gzw strategy) (wz V) (wz 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_DINIT2U) fc None m (seg_rom usegs)).
Proof using DINV_INIT L_relro L_sp L_pos L_loimg L_img L_heap L_above L_mono L_trans L_refl L_loc L_pop L_push L_own L_perm L_sep L_stk L_mi FRESH FREE MALLOC CPC_FREE CPC_MALLOC cpc_of.
  intros until lo. intros RL RSG DJS OWS HV0 HVI SAL ENV ZP CV KO LOM LOF LOR HCM HCF SP16 FRM.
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
  assert (ZH : rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2)) by exact (GzCall.rw_cells_prefix usegs _ _ _ _ ZP).
  assert (ZS : rw_cells usegs m (S + 48) [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0)])
    by exact (rw_cells_mid _ _ _ 8 5 (S + 48) ZP ltac:(cbn; lia)).
  assert (ZR : rw_cells usegs m (S + 88) [CB 24 jrest]) by exact (rw_cells_mid _ _ _ 13 1 (S + 88) ZP ltac:(cbn; lia)).
  clear ZP.
  assert (VER : bytes_at usegs m V [Z_to_bv 8 49]).
  { destruct CV as [CB _]. change (gz_bytes (zlib_version14 ++ [0])) with ([Z_to_bv 8 49] ++ gz_bytes [46; 52; 0]) in CB.
    apply bytes_at_app in CB. exact (proj1 CB). }
  pose proof (kx_disj _ _ _ _ _ _ _ _ S ENV KO DJS) as DJK.
  assert (OWS' := OWS). unfold owned_in in OWS'. apply Forall_cons_iff in OWS'.
  destruct OWS' as [(loS & hiS & HinS & HS1 & HS2) _]. cbn [fst snd] in HS1, HS2.
  unfold implM. apply impl_from_evt.
  eapply (dinit2_prefixU _ S level strategy V lo jmsg jstate); try eassumption; try lia.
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
    { apply (GzCall.disj_all_keeps usegs _ Kx m m' MU WM). unfold disj_all in DJK |- *. refine (Forall_impl _ _ DJK).
      intros [a b] H. cbn [fst snd disjoint_from] in H |- *. lia. }
    cbn [dinit2_R]. split; [apply bv_eq; vm_compute; reflexivity|].
    split; [unfold Z_STREAM_ERROR, Z_OK; lia|]. split; [unfold in_int, Z_STREAM_ERROR; lia|].
    split.
    { eapply rw_cells_transport; [exact ZH| exact MU| exact WM|]. cbn [disjoint_from zs_head cells_size csize Nat.add].
      change (Z.of_nat 48) with 48. lia. }
    unfold ZSTREAM_PUB.
    assert (ZR' : rw_cells usegs m' (S + 88) [CB 24 jrest]).
    { eapply rw_cells_transport; [exact ZR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
      change (Z.of_nat 24) with 24. lia. }
    assert (ALL : rw_cells usegs m' (S + 48) (dinit_priv jstate ++ [CB 24 jrest])).
    { apply GzCall.rw_cells_app_intro; [exact ZS'|]. replace (S + 48 + Z.of_nat (cells_size (dinit_priv jstate))) with (S + 88)
        by (cbn; lia). exact ZR'. }
    eexists. exact (rw_cells_cb _ _ _ ALL).
  - intros OK a3 a4 a5 a7 t0' t1' junkF m' MU WM MI' STK' FR ZS'.
    destruct (dinit_ok_ranges _ _ OK) as [HLV HSG].
    rewrite (init2_good _ _ _ _ _ OK).
    assert (EUSP : bv_unsigned (wz (bv_unsigned sp + -80)) = bv_unsigned sp + -80)
      by (apply unsigned_lit; destruct STK as (X & _); lia).
    assert (SPp : bv_unsigned (wz (bv_unsigned sp + -80)) mod 16 = 0).
    { rewrite EUSP. replace (bv_unsigned sp + -80) with (bv_unsigned sp + (-5) * 16) by lia. rewrite Z.mod_add by lia. exact SP16. }
    (* the stream's public part and its last 24 bytes, untouched by the prefix *)
    assert (ZH1 : rw_cells usegs m' S (zs_head ni ai ti no ao to p1 p2)).
    { eapply rw_cells_transport; [exact ZH| exact MU| exact WM|]. cbn [disjoint_from zs_head cells_size csize Nat.add].
      change (Z.of_nat 48) with 48. lia. }
    assert (ZR1 : rw_cells usegs m' (S + 88) [CB 24 jrest]).
    { eapply rw_cells_transport; [exact ZR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
      change (Z.of_nat 24) with 24. lia. }
    assert (MUO : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
    { eapply munch_weaken; [| exact MU]. intros x [H1 H2]. pose proof (GzCall.outside_mem _ _ _ x HinS H2) as Hn.
      cbn [outside]. split; [exact H1| split; [lia| exact I]]. }
    destruct (L_own _ _ _ _ _ _ _ _ ENV MUO WM MI') as [ENV1 FR1].
    assert (ENVp : env c s m' O (wz (bv_unsigned sp + -80)) tp lo).
    { eapply (L_push c s m m' O sp _ tp lo ENV); [rewrite EUSP; destruct STK as (X & _); lia| exact MUO| exact WM| exact MI']. }
    assert (KX1 : keeps usegs Kx m m').
    { apply (GzCall.disj_all_keeps usegs _ Kx m m' MU WM). unfold disj_all in DJK |- *. refine (Forall_impl _ _ DJK).
      intros [a b] H. cbn [fst snd disjoint_from] in H |- *. lia. }
    ileave. unfold init2_body. change (gmalloc gops 5968) with (gmalloc gops (1 * 5968)).
    eapply call_zcalloc; [lia| lia| lia| exact ENVp| rewrite EUSP; lia| exact SPp| exact FRM|].
    intros r0 s1' m1 t0a t1a t2a a0a a1a a2a a3a a4a a5a a6a a7a t3a t4a t5a t6a Fa fca ENVa FRa KPa FCa Ra.
    replace (ret_pc (wz 0x1f498)) with (wz 0x1f498) by (apply bv_eq; vm_compute; reflexivity).
    (* what survives the call *)
    pose proof (L_mi _ _ _ _ _ _ _ ENVa) as MIa.
    pose proof (L_stk _ _ _ _ _ _ _ ENVa) as STKa. rewrite EUSP in STKa.
    apply (GzCall.rw_cells_agree usegs m' m1) in FR;
      [| intros x Hx; apply (L_above _ _ _ _ _ _ _ x FRa); [rewrite EUSP; cbn [cells_size csize Nat.add] in Hx; lia| exact I]].
    assert (ZSa : rw_cells usegs m1 (S + 48) (dinit_priv jstate)) by keepc ZS' KPa OWS.
    assert (ZHa : rw_cells usegs m1 S (zs_head ni ai ti no ao to p1 p2)) by keepc ZH1 KPa OWS.
    assert (ZRa : rw_cells usegs m1 (S + 88) [CB 24 jrest]) by keepc ZR1 KPa OWS.
    assert (KXa : keeps usegs Kx m m1).
    { eapply GzCall.keeps_trans; [exact KX1|].
      exact (UW_DEnd.keeps_mix addr O (bv_unsigned sp) Kx m' m1 KO KPa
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
      assert (CBs : rw_cells usegs m1 (addr P) [CB (Z.to_nat 5968) jks]).
      { split; [split|].
        - cbn [cells_wf cell_wf]. split; [apply Nat2Z.inj; rewrite Z2Nat.id by lia; exact JL| exact I].
        - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact JB.
        - cbn [cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact PWR. }
      apply (implM_fresh P 5968 _ s1' _ _ (map bv_unsigned jks));
        [cbn [ms_mem]; rewrite GzCall.gz_bytes_unsigned; exact JB| unfold zlen; rewrite length_map; lia
        | apply GzCall.unsigned_bytes_range|].
      unfold implM. apply impl_from_evt.
      eapply (dinit2_stateU _ S (dinit_lv level) strategy lo (addr P) jstate jks junkF 0%N cs0);
        [lia| lia| exact SIMG| lia| lia| lia| lia| lia| lia| exact STKa| exact FR| exact ZSa| exact MIa
        | right; split; [exact EA|]; split; [lia|]; split; [lia|]; split; [exact PIMG|]; split; [lia|]; split; [exact PSEP| exact CBs] | |].
      * intros E. exfalso. rewrite EA in E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. lia.
      * intros _ mz CBz t0b' t1b' t2b' a3b a4b a5b a6b a7b' t3b' t4b' t5b' t6b' m2 AGz MU2 WM2 MI2 STK2 FR2 ZS2 GA2 GD2.
        set (jkzs := jkz jks) in *.
        assert (LOSP80 : lo <= bv_unsigned sp + -80) by lia.
        assert (LO0 : 0 <= lo) by (destruct STK as (X & _); exact X).
        assert (S63 : S + 112 < 2 ^ 63) by lia.
        pose (CA := fun mk sk Ok pW pP pH df =>
          carry c s m mz lo sp tp ra s0 s1 s2 s3 s4 s5 s6 s7 S P jkzs junkF ni ai ti no ao to p1 p2 jrest Kx mk sk Ok pW pP pH df).
        assert (SW2 : seg_ok5 S P [(S + 48, S + 88); (addr P, addr P + 5968)]).
        { unfold seg_ok5. apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
        assert (CY2 : CA m2 s1' ((P, 5968) :: O) (jw jkzs 96) (jw jkzs 112) (jw jkzs 120) false) by (eapply carry_init; eassumption).
        (* the window: zcalloc(opaque, 32768, 2) *)
        ileave. unfold i2_w. change (gmalloc gops 65536) with (gmalloc gops (32768 * 2)).
        eapply call_zcalloc; [lia| lia| lia| exact (proj1 CY2)| rewrite EUSP; lia| exact SPp| exact FCa|].
        intros rw s2' m3 t0b t1b t2b a0b a1b a2b a3c a4c a5c a6c a7b t3b t4b t5b t6b Fb fcb ENVb FRb KPb FCb Rb.
        replace (ret_pc (wz 0x1f538)) with (wz 0x1f538) by (apply bv_eq; vm_compute; reflexivity).
        change (32768 * 2) with 65536 in *.
        assert (CY3 : CA m3 s2' (match rw with Some p => (p, 65536) :: (P, 5968) :: O | None => (P, 5968) :: O end)
                        (jw jkzs 96) (jw jkzs 112) (jw jkzs 120) false).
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
        eapply dinit2_winU with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P) (jks := jkzs) (junkF := junkF) (b := 0%N) (cs := cs0); try lia; try exact SIMG; try exact PIMG; [exact T3| exact R3| exact Z3| exact A3| exact D3| exact M3|].
        intros a3d a4d m4 MU4 WM4 MI4 STK4 FR4 ZS4 GA4 GD4.
        assert (SW4 : seg_ok S P [(addr P, addr P + 212)]).
        { unfold seg_ok. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
        assert (CY4 : CA m4 s2' Ow a0b (jw jkzs 112) (jw jkzs 120) false).
        { eapply carry_seg with (df := false); [eassumption ..| exact CY3| exact INCw| exact SW4| exact MU4| exact WM4
                             | exact MI4| exact STK4| exact FR4| exact ZS4| exact GA4| exact GD4]. }
        assert (BCw4 : bcells m4 rw (gz_bytes jkW)).
        { eapply bcells_seg; [eassumption| eassumption| eassumption| eassumption| exact BCw| exact BFw| apply incl_refl
                              | exact SW4| exact MU4| exact WM4]. }
        ileave. unfold i2_p. change (gmalloc gops 65536) with (gmalloc gops (32768 * 2)).
        eapply call_zcalloc; [lia| lia| lia| exact (proj1 CY4)| rewrite EUSP; lia| exact SPp| exact FCb|].
        intros rp s3' m5 t0c t1c t2c a0c a1c a2c a3e a4e a5e a6e a7c t3c t4c t5c t6c Fc fcc ENVc FRc KPc FCc Rc.
        replace (ret_pc (wz 0x1f554)) with (wz 0x1f554) by (apply bv_eq; vm_compute; reflexivity).
        change (32768 * 2) with 65536 in *.
        assert (CY5 : CA m5 s3' (match rp with Some p => (p, 65536) :: Ow | None => Ow end) a0b (jw jkzs 112) (jw jkzs 120) false).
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
        eapply dinit2_prevU with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P) (jks := jkzs) (junkF := junkF) (b := 0%N) (cs := cs0); try lia; try exact SIMG; try exact PIMG; [exact T5| exact R5| exact Z5| exact A5| exact D5| exact M5|].
        intros a3f a4f m6 MU6 WM6 MI6 STK6 FR6 ZS6 GA6 GD6.
        assert (CY6 : CA m6 s3' Op a0b a0c (jw jkzs 120) false).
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
        replace (ret_pc (wz 0x1f570)) with (wz 0x1f570) by (apply bv_eq; vm_compute; reflexivity).
        change (32768 * 2) with 65536 in *.
        assert (CY7 : CA m7 s4' (match rh with Some p => (p, 65536) :: Op | None => Op end) a0b a0c (jw jkzs 120) false).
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
        eapply dinit2_headU with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P) (jks := jkzs) (junkF := junkF)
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
        replace (ret_pc (wz 0x1f594)) with (wz 0x1f594) by (apply bv_eq; vm_compute; reflexivity).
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
           assert (PIMGu : addr P + 5968 <= 0x10000 \/ 0x63000 <= addr P) by (unfold img_ok in PIMG; lia).
           assert (LAY : dlay_ok L).
           { subst L. unfold img_ok in *. constructor; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab]; try change (2 * 32768) with 65536;
               first [ assumption | unfold blk_ok; repeat split; first [lia| assumption] | repeat split; lia | idtac "STUCKGOAL"; match goal with |- ?g => idtac g end; fail 1 ]. }
           assert (BEL : dlay_below L lo (bv_unsigned sp)).
           { subst L. unfold dlay_below, dimg_S, dbel_S, dbel_NI. cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI].
             repeat split; first [lia | (destruct SIMG as [SI|SI]; [left; lia| right; lia])]. }
           destruct (cb24_split _ _ _ ltac:(destruct Q9 as [[[QL _] _] _]; exact QL) Q9) as (dt0 & p30 & adl0 & resv0 & ZR9).
           rewrite A0b, A0c, A0d in A9.
           change (i2_end (gfree gops) P (map bv_unsigned jks) (dinit_lv level) strategy (Some pw) (Some pp) (Some ph) (Some pb)
                     jkW jkP jkH jkB)
             with (@mret St _ (@inl (dstate ptr) Z (mkDState (dinitG2_of (G5 (gz_bytes (DInstance.zero_past8 (map bv_unsigned jks))) (gz_bytes jkW)
                     (gz_bytes jkP) (gz_bytes jkH) (gz_bytes jkB)) cs0 (dinit_lv level) strategy) P pw pp ph pb))).
           rewrite gz_zero_past8.
           apply implM_ret. rewrite A0e.
           eapply evt_mono.
           { eapply dinit2_last_okU with (lv := dinit_lv level) (sg := strategy) (lo := lo) (jks := jkzs) (junkF := junkF) (b := 0%N)
               (cs := cs0) (L := L) (jkw := gz_bytes jkW) (jkp := gz_bytes jkP) (jkh := gz_bytes jkH) (jkb := gz_bytes jkB)
               (m1 := mz) (dt0 := dt0) (p30 := p30) (adl0 := adl0) (resv0 := resv0);
               try lia; try exact SP16;
               [exact LAY| exact BEL| exact T9| exact R9| exact H9| exact Z9| exact ZR9| exact A9| exact D9| exact CBz| exact G9
               | exact BCw9| exact BCp9| exact BCh9| exact BCb| exact (L_relro _ _ _ _ _ _ _ E9)| exact M9]. }
           intros ms' POST.
           destruct POST as (t0z & t1z & t2z & a0z & a1z & a2z & a3z & a4z & a5z & a6z & a7z & t3z & t4z & t5z & t6z & mzE & -> &
                             MUz & WMz & MIz & STKz & EA0 & ZSz & STz).
           unfold gz_post. exists t0z, t1z, t2z, a0z, a1z, a2z, a3z, a4z, a5z, a6z, a7z, t3z, t4z, t5z, t6z, Fe, fce, mzE.
           split; [reflexivity|]. split; [exact FCe|].
           (* env: back at sp in m9; the reset's writes (stream, state, head) are the gz layer's own *)
           pose proof (stk_of_rw_cells usegs _ _ _ R9) as STK9F.
           assert (STK9' : stk usegs m9 (bv_unsigned (wz (bv_unsigned sp + -80))) (bv_unsigned sp))
             by (rewrite EUSP; destruct STK9F as (X1 & X2 & X3); split; [lia|]; split; [lia|];
                 intros a Ha; apply X3; cbn [cells_size csize] in *; lia).
           pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ E9 ENV ltac:(rewrite EUSP; lia) STK9') as ENVsp.
           assert (MUO' : munch ((lo, bv_unsigned sp) :: fp_of addr ((pb, 65536) :: (ph, 65536) :: (pp, 65536) :: (pw, 65536)
                                                                    :: (P, 5968) :: O)) m9 mzE).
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
           { eapply GzCall.keeps_trans; [exact K9|]. apply (GzCall.disj_all_keeps usegs _ Kx m9 mzE MUz WMz).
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
           unfold zs_rawU in ZSz. apply rw_cells_appU in ZSz. destruct ZSz as [ZP' ZQ'].
           split; [exists p1, p2; exact ZP'|].
           split.
           { unfold zrd. cbv zeta. split; [| split; [exact STz| apply DINV_INIT; [exact HLV| exact HSG]]].
             exists p30, resv0. cbn [cells_size csize zs_pub Nat.add] in ZQ'. change (Z.of_nat 48) with 48 in ZQ'.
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
           eapply dinit2_last_failU with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P) (jks := jkzs) (junkF := junkF)
             (b := 0%N) (cs := cs0) (pW := a0b) (pP := a0c) (pH := a0d); try lia; try exact SIMG; try exact PIMG;
             [| exact T9| exact R9| exact Z9| exact A9| exact D9| exact M9| exact (L_relro _ _ _ _ _ _ _ E9)|].
           { destruct NUL as [E|[E|[E|E]]]; rewrite E in *; cbn [oadr] in *;
               [left; exact A0b| right; left; exact A0c| right; right; left; exact A0d| right; right; right; exact A0e]. }
           intros a1j a2j a3j m10 MU10 WM10 MI10 STK10 FR10 ZS10 GA10 GD10.
           assert (SW10 : seg_ok S P [(S + 48, S + 88); (addr P, addr P + 212)]).
           { unfold seg_ok. apply Forall_cons; [cbn [fst snd]; lia|]. apply Forall_cons; [cbn [fst snd]; lia| apply Forall_nil]. }
           assert (MUO10 : munch ((lo, bv_unsigned (wz (bv_unsigned sp + -80))) :: fp_of addr Ob) m9 m10)
             by (eapply munch_weaken; [| exact MU10]; eapply seg_sub; eassumption).
           destruct (L_own _ _ _ _ _ _ _ _ E9 MUO10 WM10 MI10) as [ENV10 FR10'].
           rewrite EOb in ENV10.
           rewrite A0b, A0c, A0d, A0e in GA10.
           ileave. change (i2_fail (gfree gops) P rw rp rh rb) with (dend_actk gops rb rh rp rw P (@mret St _ (@inr (dstate ptr) Z Z_MEM_ERROR))).
           eapply (dend_callKU gops cpc_of cstack_of addr env frame CPC_FREE FREE L_mi L_stk L_sep L_own L_push L_pop L_loc
                     L_trans L_mono L_above L_refl _ _ O S 666 rb rh rp rw P (wz 0)
                     (wz (ds_window_size (s_setup (orc jkzs) 0%N cs0 2 15 8))) (jp jkzs 12 4)
                     (Kx ++ [(S, S + 56); (S + 88, S + 112)])).
           { right; right; right; reflexivity. }
           { lia. } { exact SAL. } { lia. } { lia. } { lia. } { lia. }
           { exact OWS. }
           { apply Forall_app. split.
             - unfold kx_off in KO. refine (Forall_impl _ _ KO). intros iv [H|H]; [left; exact H| right; rewrite EUSP; lia].
             - apply Forall_cons; [left; eapply (UW_DEnd.owned_in_shrink addr); [exact OWS| lia| lia]|].
               apply Forall_cons; [left; eapply (UW_DEnd.owned_in_shrink addr); [exact OWS| lia| lia]| apply Forall_nil]. }
           { unfold disj_all. apply Forall_app. split.
             - unfold disj_all in DJS. refine (Forall_impl _ _ DJS). intros [a b] H. cbn [fst snd disjoint_from] in H |- *.
               destruct H as [H _]. split; [lia| exact I].
             - apply Forall_cons; [cbn; split; [lia| exact I]|]. apply Forall_cons; [cbn; split; [lia| exact I]| apply Forall_nil]. }
           { destruct rb; cbn [UW_DEnd.opos bfresh] in *; [lia| exact I]. }
           { destruct rh; cbn [UW_DEnd.opos bfresh] in *; [lia| exact I]. }
           { destruct rp; cbn [UW_DEnd.opos bfresh] in *; [lia| exact I]. }
           { destruct rw; cbn [UW_DEnd.opos bfresh] in *; [lia| exact I]. }
           { exact ENV10. }
           { exact (rw_cells_mid _ _ _ 1 4 (S + 56) ZS10 ltac:(cbn; lia)). }
           { exact (rw_cells_mid _ _ _ 0 4 (addr P) GA10 ltac:(cbn; lia)). }
           { exact (rw_cells_mid _ _ _ 18 4 (addr P + 96) GA10 ltac:(cbn; lia)). }
           { rewrite EUSP. lia. }
           { exact HCF. }
           { exact SPp. }
           { exact FCe. }
           intros s6' m11 t0k t1k t2k a0k a1k a2k a3k a4k a5k a6k a7k t3k t4k t5k t6k Fk fck ENV11 FR11 KP11 FC11 ZS11 EA11.
           replace (ret_pc (wz 0x1f648)) with (wz 0x1f648) by (apply bv_eq; vm_compute; reflexivity).
           apply implM_ret.
           (* the saved registers through the writes and deflateEnd *)
           assert (FRC10 : rw_cells usegs m10 (bv_unsigned sp + -80)
                             [CB 8 junkF; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
           { eapply rw_cells_transport; [exact R9| exact MU10| exact WM10|]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
           assert (FRC11 : rw_cells usegs m11 (bv_unsigned sp + -80)
                             [CB 8 junkF; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
           { apply (GzCall.rw_cells_agree usegs m10 m11 _ _ FRC10). intros x Hx.
             apply (L_above _ _ _ _ _ _ _ x FR11); [rewrite EUSP; cbn [cells_size csize Nat.add] in Hx; lia| exact I]. }
           pose proof (L_stk _ _ _ _ _ _ _ ENV11) as STK11. rewrite EUSP in STK11.
           pose proof (L_mi _ _ _ _ _ _ _ ENV11) as MI11.
           eapply dinit2_end_retU with (S := S) (lv := dinit_lv level) (sg := strategy) (lo := lo) (P := addr P)
            ; try lia; [exact STK11| exact FRC11| exact MI11|].
           intros a1l a2l a3l a4l a5l a6l a7l. apply evt_done. unfold gz_post.
           exists t0k, t1k, t2k, (wz (-4)), a1l, a2l, a3l, a4l, a5l, a6l, a7l, t3k, t4k, t5k, t6k, Fk, fck, m11.
           split; [reflexivity|]. split; [exact FC11|].
           pose proof (stk_of_rw_cells usegs _ _ _ FRC11) as STKF.
           assert (STKF' : stk usegs m11 (bv_unsigned (wz (bv_unsigned sp + -80))) (bv_unsigned sp))
             by (rewrite EUSP; destruct STKF as (X1 & X2 & X3); split; [lia|]; split; [lia|];
                 intros a Ha; apply X3; cbn [cells_size csize] in *; lia).
           split; [exact (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV11 ENV ltac:(rewrite EUSP; lia) STKF')|].
           split.
           { eapply L_trans; [eapply L_trans; [exact F9|]|].
             - exact (L_mono _ _ _ _ _ sp _ [] [] FR10' ltac:(rewrite EUSP; lia) (fun x H => H)).
             - exact (L_mono _ _ _ _ _ sp _ [] [] FR11 ltac:(rewrite EUSP; lia) (fun x H => H)). }
           split.
           { eapply GzCall.keeps_trans; [eapply GzCall.keeps_trans; [exact K9|]|].
             - apply (GzCall.disj_all_keeps usegs _ Kx m9 m10 MU10 WM10). eapply seg_disj; eassumption.
             - eapply GzCall.keeps_incl; [exact KP11| apply incl_appl, incl_refl]. }
           cbn [dinit2_R]. split; [apply bv_eq; vm_compute; reflexivity|].
           split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [unfold in_int, Z_MEM_ERROR; lia|].
           (* the stream's cells through the writes and deflateEnd *)
           assert (AG1 : GzCall.agree_on m10 m11 S 56)
             by (eapply GzCall.keeps_agree_iv; [exact KP11| apply in_or_app; right; left; reflexivity| lia| lia]).
           assert (AG2 : GzCall.agree_on m10 m11 (S + 88) 24)
             by (eapply GzCall.keeps_agree_iv; [exact KP11| apply in_or_app; right; right; left; reflexivity| lia| lia]).
           assert (ZH10 : rw_cells usegs m10 S (zs_head ni ai ti no ao to p1 p2)).
           { eapply rw_cells_transport; [exact H9| exact MU10| exact WM10|]. cbn [disjoint_from zs_head cells_size csize Nat.add]. lia. }
           assert (ZR10 : rw_cells usegs m10 (S + 88) [CB 24 jrest]).
           { eapply rw_cells_transport; [exact Q9| exact MU10| exact WM10|]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
           split; [apply (GzCall.rw_cells_agree usegs m10 m11 _ _ ZH10); intros y Hy; apply AG1; cbn [zs_head cells_size csize] in Hy; lia|].
           unfold ZSTREAM_PUB.
           assert (MSG10 : rw_cells usegs m10 (S + 48) [C8 (wz 0x1055e)])
             by exact (rw_cells_mid _ _ _ 0 1 (S + 48) ZS10 ltac:(cbn; lia)).
           pose proof (GzCall.rw_cells_agree usegs m10 m11 _ _ MSG10 ltac:(intros y Hy; apply AG1; cbn in Hy; lia)) as MSG11.
           pose proof (GzCall.rw_cells_agree usegs m10 m11 _ _ ZR10 ltac:(intros y Hy; apply AG2; cbn in Hy; lia)) as ZR11.
           assert (ZT : rw_cells usegs m11 (S + 56) ([C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)] ++ [CB 24 jrest])).
           { apply GzCall.rw_cells_app_intro; [exact ZS11|].
             replace (S + 56 + Z.of_nat (cells_size [C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)])) with (S + 88)
               by (cbn; lia). exact ZR11. }
           assert (ALL : rw_cells usegs m11 (S + 48)
                           ([C8 (wz 0x1055e)] ++ ([C8 (wz 0); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)] ++ [CB 24 jrest]))).
           { apply GzCall.rw_cells_app_intro; [exact MSG11|].
             replace (S + 48 + Z.of_nat (cells_size [C8 (wz 0x1055e)])) with (S + 56) by (cbn; lia). exact ZT. }
           eexists. exact (rw_cells_cb _ _ _ ALL).
    + (* the state's allocation failed: Z_MEM_ERROR, nothing allocated *)
      cbn in Ra. apply implM_ret.
      eapply (dinit2_stateU _ S (dinit_lv level) strategy lo 1 jstate [] junkF 0%N cs0);
        [lia| lia| exact SIMG| lia| lia| lia| lia| lia| lia| exact STKa| exact FR| exact ZSa| exact MIa| left; exact Ra| |].
      * intros _ t0'' t1'' a1'' a2'' a3'' a4'' a5'' a6'' a7''. apply evt_done. unfold gz_post.
        exists t0'', t1'', t2a, (wz (-4)), a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3a, t4a, t5a, t6a, Fa, fca, m1.
        split; [reflexivity|]. split; [exact FCa|].
        pose proof (stk_of_rw_cells usegs _ _ _ FR) as STKF.
        assert (STKF' : stk usegs m1 (bv_unsigned (wz (bv_unsigned sp + -80))) (bv_unsigned sp))
          by (rewrite EUSP; destruct STKF as (X1 & X2 & X3); split; [lia|]; split; [lia|];
              intros a Ha; apply X3; cbn [cells_size csize] in *; lia).
        split; [exact (L_pop _ _ _ _ _ _ _ _ _ _ _ ENVa ENV ltac:(rewrite EUSP; lia) STKF')|].
        split; [exact FRca|]. split; [exact KXa|].
        cbn [dinit2_R]. split; [apply bv_eq; vm_compute; reflexivity|].
        split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [unfold in_int, Z_MEM_ERROR; lia|].
        split; [exact ZHa|]. unfold ZSTREAM_PUB.
        assert (ALL : rw_cells usegs m1 (S + 48) (dinit_priv jstate ++ [CB 24 jrest])).
        { apply GzCall.rw_cells_app_intro; [exact ZSa|].
          replace (S + 48 + Z.of_nat (cells_size (dinit_priv jstate))) with (S + 88) by (cbn; lia). exact ZRa. }
        eexists. exact (rw_cells_cb _ _ _ ALL).
      * intros E. exfalso. rewrite Ra in E. apply (f_equal bv_unsigned) in E. vm_compute in E. discriminate E.
Qed.

End DInit2Call.
