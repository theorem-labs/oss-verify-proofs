(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Frame SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit F_fwritex.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require Import DInit2 DInitKit DInit2b DInit2c DInstance ZAlloc DEnd DEndBr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DInit2Call () := KReplay.lz_vm "##~1I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list!sF?prod!sF/!u@4Z!sd?bool00C<9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only7PlainE03GzW:DInit2Call!s1-3Mid5carry!ta25Logic3and00C!x#@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3add!siA;bv_unsigned!xq>Z03!xLG1K!x&A1C9!v|h2Gz;GzContracts5keeps!t&j3Lib5Image5pseg!s}o3Mem7mem_inv!t|oFrame3stk!s{n4Step8rw_cells!xFB2I!uDnCells4cell00K!s~y1!{Q@2!vekGzW7!~O%b;dinit_priv2!{km5GzRel7zs_head!vKz5!xk<3nat!#8E-!sE71!vkv7!vk%A!#:R?!tGo9DInstance3cs0!uHv8!uH%D1!t&~!u-k1P7Z_dview8!sI$_onC4!#9w%5Lists4List4incl!{Qs5fp_ofK!#>@@1!#=Z~!#=Z38owned_OP!#:zoDeflCalls!t,&inK!#>d;1!#9BtivlC!t>78eq_ind_r!#?Y;2le!sB<>pow_pos_nonneg!sj>t!#7G?1!#A#<pow!#B,74True00!s_<:pow!te&!w/82eq01!#Dj;:comparison!t2>7!sL%eI!|<'9micromega:ZM!s1';!s\%!x5$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#H#<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#GA-!uq81!vX<8B!uJ&C!y%@CZ!sT$Checker_sound!tB=bool!zj4!{+,0!t:A=!t:0C!yw<4find!#MC~!#MC4EUSPm!#5Bs7outside!#<hlP6GzCall;keeps_trans!#=nm4DEnd9!t&%mix!u-u:!t&%incl!#4,?3!sD@1!#4,E8!{+<!#Ud&2K!#7t<1!#:A76!#:A$!v5u>!#L{&!sS%!#85;6of_natC!#H\r:!tK%size!}M6;ZifyClasses7rew_iff!sMB9and_morph!#>&8iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!#:/;3na!#;dH5!sJF3!z#u!#G}+!#3;q!yX&keep!t%s?!#E}&_shrink!whB;!z`&_revC;!#9;~!#9;,:!vv%keep!#=oH!xn7!#C0:2!syD5Psatz06!sOK2!tLN!#AIE7!#=C~!#=C36seg_ok!#=Ds5munch!s}uwmono!s}t<!t|$_weaken!wF~!wF57seg_sub!#;Mudisj_all!|W$s!#Sr~!#Sr4seg_disj!#F\8or00!#3T~!#3T/Edisjoint_from_forall'!#XX6;F!sB$_imp!#S\2!#:3,fst!sC=snd!#:&E6!{#t=!u[0!t,tB!#B1'transport!#9/A8or!#@A%!tZm3Mem2wa!#A;73notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!tvj1P6Z_drepA!#:c$on_of_!#5c$!#CC7eq!#K?%!#3|~!#3|7ok!#dPn8!t0$Kit2jw!|k79incl!#E}$!#48~!#487sub0!#T6A2!td~!td59!#5v&0".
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
  ltac2:(KReplay.run1z (kr_t_DInit2Call ()) [] "#%Ykp%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1O1S14!s/'5O1S16O1S17g002;Q10Q11Q!sG'pB1!t-$8p,2Stg002]S19g003=S1:p,3ptrg003]S1;O2S1<O1S1=Q!sV&Q1=Q17!s%%g004;S1>g004[S1?f9f8f7f3f2f1f0O7g006NS1@p,3envp,1cf9f:f8g006iQ16g007OS1Ag007lS1BQ16p,2spO2S1Cg008V!uf294S1D!s4$!ul$S1EO1S1F!s2%GO1S1HO1S1IO2S1JO2S1Kp,2tpp,2loO7Q1@p,5framep,1cp,1sf9p,1mf:!tE$g009YS1LQ1:Q1;Q!ut%MO1S1N!sc$g00:9S1Og00;US1Pp,2Kx!sf%O4!sF%<lS1QQ1Pf:O2!s8%>CS1R!s8$!tT$Q1J!sR'?XS1S!s@$Q1Jg00A1S1Tg00AQS1Ug00BiS1Vp,2s8O1Q1TQ1UQ!s6%7!s626!s625!s624!s623!s622!s621!s620!s61raO1Q1LQ1UO1O3!s$5S1W!uY$Q!uT+Ap,1Sg00DAS1X!{+1D!x9+Y!s,%Z!s,%[O2S1\g00D_p,4addrp,1P!sB%]!t,0!t&&F>p,2nip,2aip,2tip,2nop,2aop,2top,2p1p,2p2O8S1^!tp7Q!tk0DQ!yt%_O1S1`!|j'aO2S1b!v,%g00GVg00HnS1cQ!s%gg00IMS1d!t:%eO1S1f!tH%!s$GS1gp,5jrestO2!wh,S1h!vO2!vn-g00IlS1ip,1Sp,3jksg00KGS1jg00KeS1kf4f3f2O7!vP5!sm-!vY$D!vY-!s%/`!ty7lO2S1mQ1>Q19!tw$f1g00M>!tS%Q1jQ1kO3S1ng00NZ!s<3oi204dfinn01120000!s'$S1pO4g00P6S1q!tr8!to+!s+%Y!tc1rO2S1sQ1mp,3mzvf:O4O2!s$5g00QPS1tQ1Mg00QiS1u!#65$!t>&!y5$<g00S?S1v!sA%Q1;p,1PQ!{g6!s+/_!vJ5O1S1wO4p,1O!|m%xQ!t>2f9O3O3!#6d,8f9f7Q!#5T0!#5Q-f<f9f=f:Q1KQ!#53$OQ1P!s}4<O3f>f;O4Q1?f<f;f:!#80%6O7!#9<$!s+5f0!tV-;f<!t3$!#7+B<p,1mf=p,2sp!t_&@!tb%!#6b+=!z?&QQ1Pf=O2!s3$R!s3$!#6X/!za&=Q1JQ!#480=Q1\Q!#3D0=!~V%^!sM2bQ!|B1=!y_2!|=-!zR%f7f6f5!|31=Q!{F14Q1nQ1o!zp1O4Q1qQ!z2/=!z29!vU7=!v7$>!vU@>!vU/>!vU/>!vU7>!vU5>!vU5>!vU6>!vU5>!vUD!yc&!sn2!vU05!vUI>!vU7Q!}Z$Q!|@6=!|@2<f=f;!|@?@f=fAf>!|@B@O3fBf?O!|@$@f?f>f=!|H%!|@A!xG2?!x%$@!xG@A!xG/A!xG/A!xG7A!xG5A!xG5A!xG6A!xG5A!xGD;f:f9!xG1A!xG28!xGIA!xG9!v-4B!v-/B!v-/B!v-7B!v-5B!v-5B!v-6B!v-5B!v-D!xr&!sn2!v-09!v-IB!v-5!{M=A!{M2@fAf?!{M?DfAfEfB!{MBDO3fFfCO!{M$DfCfBfA!{U%!{M?!wx3D!wx/E!wx/E!wx7E!wx5E!wx5E!wx6E!wx5E!wxD!}r$!wx1E!wx2<!wxIE!wx7!un'F!un/F!un7F!un5F!un5F!un6F!un5F!unD!x5&!sn2!un0=!unIF!un3!zf=E!zf2DfEfC!zf?HfEfIfF!zfBHO3fJfG!zf%HfGfFfE!zn%!zfA!w`$H!w`/I!w`7I!w`5I!w`5I!w`6I!w`5I!w`D!|u$!w`1I!w`2@!w`II!w`5!u_'J!u_7J!u_5J!u_5J!u_6J!u_5J!u_D!wh&!sn2!u_0A!u_IJ!u_1!z?=I!z?2HfIfG!z??LfIfMfJ!z?BLO3fNfK!z?%LfKfJfI!zG%!z?A!wQ$L!wQ7M!wQ5M!wQ5M!wQ6M!wQ5M!wQD!|A$!wQ1M!wQ2D!wQIM!wQ3!sv'N!uH5N!uH5N!uH6N!uH5N!uHD!wD&!sn2!uH0E!uHIN!uH/!yq=M!yq2LfMfK!yq?PfMfQfN!yqBPO3fRfO!yq%PfOfNfM!yy%!yqA!uh$P!w:5Q!w:5Q!w:6Q!w:5Q!w:D!{^$!w:1Q!w:2H!w:IQ!w:1!st'R!u35R!u36R!u35R!u3D!vr&!sn2!u30I!u3IR!u3,!yE=Q!yE2PfQfO!yE?TfQfUfR!yEBTO3fVfS!yE%TfSfRfQ!yM%!yEFT!v}5U!v}6U!v}5U!v}D!zw$!v}1U!v}2L!v}IU!v}/!sr'V!tv6V!tv5V!tvD!vJ&!sn2!tv0M!tvIV!tv'!xs=U!xs2TfUfS!xs?XfUfYfV!xsBXO3fZf!~U$?fXfWfVfU!x{%!xsFX!vh6Y!vh5Y!vhD!z:$!vh1Y!vh2P!vhIY!vh,!sp'Z!t`5Z!t`D!uy&!s[0!t`2Q!t`IZ!t`%!xH=Y!xH2XfYfW!xH?\fYf]fZ!xHB\O3f^f[!xH%\f[fZfY!xP%!xHF\!vR5]!vRD!yS$!vR1]!vR2T!vRI]!vR'!sn'^!tKD!uP&!tK/^!tK2U!tKI^O4!wu?]!wu2\f]f[!wu?`f]faf^!wuB`O3fbf_!wu%`f_f^f]!w}%!wuF`!v=D!xk$!v=1a!v=2X!v=Ia!v=%!sl'b!sl2Y!slIbO4!w%=a!w%2`faf_!w%?dfafefb!w%BdO3S1yfffc!w+%dfcfbfa!w4%!w+Fd!ua2[!uaIe!ua0y!uP0cfd!u,$!uP<gfdfhfe!uPBgO3fiffO4g00S_fhf3!wi$g00UUS1z!sS1hQ1T!t\$v!#zr$!yR2!#`X2wO2S1{O4Q1NO3S1|!yY&!s{D1S!#vC7!#rk'!#x3%}!#o;-~O2S20!t:'21!vX,!ug1!#o`$S22!v$4hO3O3!#3B'!ts2iQ!u5;iQ!t;-!s}6i!s}%Q1?fifhfgfffefdfcO7f0!ss4k!t5<l!t5Bl!t5'!sa5m!saBmO3O3Q1?fmflfkfj!tv%!tn8o!sqBpO3O3g00W4S2!zk/ofpfn!#qrEop,1mfp!#hz+S2!v+%!#`{0pO4S25!s?$QQ1PfpO2S26!s6$R!s6$!#RK+S27!#3x+p!#Kp&S28!s<0!#Eg$S29!s<-!#@0'S2:!sS0!#:}$S2;!sS0!{`0!#6D4!vz$O7S2<O4S2=!sw0!~y0j!~y9S2>!~|3!u|$?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2f;Q23Q24Q2Hp,7L_trans!wF+r!wH&s!wJ,fbp,6L_mono!x9$rfo!sE-KQ1NQ1Lg00WOS2IO1f:g00XdS2J!~+$JQ1;g00YBS2Kf0Q1CO2i211zpB0121g00Y^S2L!~F'!~7%2M!#~@&!s%%!~F$S2N!s,%OO2S2Pg00ZFS2Qg00ZbS2RQ2MO2S2SQ2KQ2RQ2OO2Q2QQ2Rg00[@S2TQ2M!s<$S2UO2!#7D$S2V!s/'W!s^'!sl$Xg00[]S2Yg00\9S2Z!sc%f1O3pB0000i222Ha!u:$2S2[Q2XQ2Y!si'!t-+pB1!sF$\Q2LQ!uK&2Q2NO1S2]O1S2^O2S2_Q!u+,^!u+'Q!u#&!sH$`!u#,a!s/'b!tB'!tj%^!tj,!td'c!td1`!td3df1g00\]S2eg00]7g00]]!uz'O2Q2SeS2fO1S2gQ2af4Q!s3%hQ2V!xH$Lg00^>S2iO1Q19Q2iO1g00^jS2jQ1;f1O2S2kg00_HS2lQ1;!sE$_fS2mg00`JS2n!s;'a5S2og00aTS2pQ2pg00b4S2qg00bTS2r!yY%c?S2s!s1&bS2t!tS$3O2S2ug00dES2!#96$IO2S2wO3S2xg00dhS2yQ2uO4g00eOS2zO7g00eoQ!tN&Q2qO2S2{g00fQf0f2Q2eQ1>g00gCS2|O2g00gc!s8%h=f0f!v:$|O3dg00hiQ1;Q2Rf1O3O4S2}i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!wz$6!sr$KQ1Af0!u=&~f0!w}$126!|K%1i277__arith!si$7i287__sat67!s7$8i29!s7&5!s7$9i2:!s7&4!s7$:!s=';!s=&6!s7$;!se%Q1BQ16Q1KO2S30g00iHS31O6!w@%k;Q1LQ!~F$0O2f0i2<1H!u4$<i2=1x!s1$=O<O!#3l$5Q2Gg00lT!#7d/sfpf^g00n2!#=03Q1C!sN$!#3h%KOg00oL!#@F6qO3Q22!sr$9f0O7Q17!v[$C!u7%f0O2S32O2p,7L_abov!#AK$tfqfufr!#4g$f1f<Q!#4W,Q!#4R$!sf$2O2O2!#4T$S33Q2PQ2WQ2[Q2\Q2_Q2bQ2cQ2dQ!|'$Q!{|,!v>%!{z010iS34!t,$!|$$2O2S35f1g011GS36!zE$O4S37Q!|7+11eS38!zb,oQ!|$$Q2qQ2m!s=9r!t0$uQ2yQ!|'&!#6O%2S39O4Q!{`%12IS3:Q2pO1!spBxQ2yQ!s`+S3;O8Q2{Q2}!{B%!{6%!{,%!z}%i2>4__x!vS%>!v+&2Kf0f1O2!{?&1!{?$!uy%<!#4>,6!s+$>!wD+8O2Q1Cf7O!t6%!{A&!zw%!{'/!zx030Q31O6g012kS3=O;i2?2H!zR%?!zX&:O7!zX$6Q2Fp,4L_mi!#@/9f!ug$3Q27Q2Ep,5L_stk!sR?!#?a/30O4g013GQ1;Q30!v+$!sF$r!sW%0O4!ys%f0Q1J!u-$!sG&q!#@J+f0i2@1X!uU$@!s+%!t`$8Q2Dg013cQ1Pfs!#@d&fRQ17Q1@!w1$JQ32!#9C$32Q1AQ1Jg015DS3>g015dS3?Q1WO1O1S3@!#XD$!|7M33g017@!t9,!wz%!z$$AO2S3B!tF$A!tF%Q3>!$?cU!s%~!s%?gO1!s$AS3C!s95DO1!s$aS3EO1S3FO2S3GO2S3!#x}%!vh21XQ1HO1S3IO2S3JO!|U$Kg017gQ3BQ3H!sW4;f!#>N$=Q3IO1S3LO2S3MO2g018PS3NQ3BO1g018nS3O!}i'Q!s^/!s4$!{'$NQ2Qf1f0O2O1i2A1y!sH$A!t-'AQ3AQ2e!sQ$AO2Q3GQ3Mg019SS3P!#5r&!s%/A!t5/!s1:A!tb'eQ1;g01:9!s7%g01:\Q1A!t^&4O2i2B1m!s]$Bi2C1n!s1$CS3Q!u~$J!th&1JO2Q3FQ3Lg01;@S3Rg01;eS3S!tg,3>!zq$!t_83S!uY'>f0O1!#8p%=S3TQ3EQ3I!sD'IO2O<OBO<O6f0O4Q3K!#98Fp-0!tU'!#9;0Q!#8j+Q!#8e8g01<D!#7u73;g01<h!sB7f4O6O7Q!#8^&!#81D!s+$>i2D4__p!#@D$D!u'-!~n$2~f1!#81$Q!#816!s+$Df0!yo$BQ16f9O2S3UQ3!wa$U!#8E$4!#8ELi2E3Hx0!s3$E!#8R&Q3=O;!tn$!#8G%g01=L!#6&&3@O4e!#8W%9Q2Cg01>gS3V!#?H1!#O}$fsfpg01@BS3W!sG2p,1SQ20!sN$AQ1\!yQ$?Q1]!~4$2S3Xf1!#>xK!x`22k!x`+!#>0Fs!s2'!#G'$[O2O3S3Y!#=T%!xDAQ!#A0'Af0!sb$S3Z!#EN+p,1SO1!wWMg01AbS3[!#>1$!v5'CO1S3\O2S3]Q20!#>O&!vY$XQ1GO1S3^O2S3_!sD%!#4<+K!#4</K!}['NQ2K!#4<&!sC$!#47%S3`Q3]Q3_Q!#3|^3!#z_$\!#3=&\O2Q3\Q3^Q3RQ!#33KTQ3CQ3^!~s'^!~s%Q20!s%$!s;$20O2S3aO<!y>~!y>%!y8$3Y!y8&!t[$3!yQ7~!yQ%b!yQN!vP$Z!sz$!yZ&~O2S3c!yZ]O4Q2KQ3X!v>$eO:f9fNO:!}g$:Q2BQ!}b4!#ZK%!~@$!}^;!#b7-!}`&^!}`'d!}`~!}`1u!vwHS3!y5%Kf0!#Oj+S3f!viUQ!}@'!un+DO1S3gO2S3h!}A,\!}-C3`Q3h!~+$!|f`!#^W$1!#<6%!uC$2Q3gQ1[!|iSDQ1[!}V'[!|i0!|^~!|^+3YQ2yQ!|5Q3ZQ!{{fd!{{-J!{{&;Q2A!{{5!#c1$!{z@!sI$AQ1b!{x'h!{x'i!#:Z~!#:Z>a!#4/$j!#:ZVaO2S3k!w%]!|;+!v0&1gO1S3lO2S3m!#:U/bQ1XQ1ZO1S3nO2S3o!|MGmQ3o!#:5cbQ1b!{]'bO2Q3lQ3n!|JR1gQ3n!#:5&n!|J~!|J9!#:&%j!#:&&n!#:&&!#9lTk!sd$!|egi!|e-F!|e&=Q2@!#9b6!#lZ-2<!|o;!#m$/{!s62!#v&1!}4%2<!}4'pf5!wLH3eQ!#8c$!ss-O1S3q!uvM!#8o,!t`21c!s%~!s%~!s%~!s%~!s%A3E!#V12rO1!s$~!s$~!s$eS3sO1S3tO2S3uQ1{!#7>%s!s1%!#7'@uQ1s!#@Rc!|7-!~l2e!$%M2O2Q3tQ1r!#@mRsQ1r!#86&r!#7I%1{Q1{!s;'{O2S3v!#7T~!#7T-!#=6+r!#=6$w!#=R6w!sB%x!#7mPf0!s|$S3y!s3&wO2S3z!#7y&Q!#4|N!#7t%p!v>$!#7t$B!#7t%>Q2?Q1>!#|f%t!#|f10!$0a:!sT$r!sT$pO4i2F3GDk!th$Ffj!sE&s!sE$nO4!#8|3!s_%nftfq!#8r3r!#8r2!sR$AQ1m!#Bl&n!{V$2S3{f6!#Bl~!#Bl<l!x@%|!#BlVlO2S3}!x5XS3~!#Bj,!v-%rO1S40O2S41!~R,!$l7$!#~m-F!#3+'42O2S43!~tF41Q43!#BycmQ1m!}T'mO2Q40Q42!~VSrQ4!#yz$;Q42!~V0!~K~!~K23|!xm&!tP$!#By$!~2RQ3}!sd$Q!}~\S4!~%%{!~%+:f0O:!t6$F!}-0o!}-<o!}-Zo!}-&45f6Q3~Q!tY%45!tY7i2G1bn0112G01020101f>O1g01BMf!$1$0sfpf=!#DYD!sZ%!#D0I!~Pd3w!~:Q3y!x?X!#T?~!zr'!zeS3}!z]\:f9!uHf!#}zW!}P$2RO2S46g01DAS47!#\F,!#}uG46!xi0!#lgB!t@$QQ2Rf!#Rb%2R!#}e%r!$%^$!#lU+!#KS1p,2P0O2!vxM!vt=!$5['5O1S48O2!$5P+!s4%!$5P,48O2S49!ti'S4:!s/%!$5M/48!$5M2!$5J/!se,!uP$2Q2gQ4:!xF$af7Q2fO1!$'},;Q1TQ2ig01Dhg01ETS4;!#tX$F=S4<!sG$fO2Q!s<$Q!s7&e!s73cQ1dO1O2!s6'dO2O3!$AK$1FfO2!yc'O3!#rz+4!{e$!s+%!$+|$f3!$,B%3O2O4f!sJ+5f3!sI'O4O4!zEa!$,;$EO2S4=!#>x,!s=%YO2S4>Q2wO3!zV3!t;W4>Q47g01GRS4?Q!{k,MO2S4@Q11Q2]O1!t:i3xQ2yQ4=!|^P!#4+$!tj%4@Q16!tZ+O8O8!#vVJH4__x3!s4$HQ!yn+2Kf1Q1Af2Q1I!$<I$Qf3Q2`!$/|'2Q1wO2f3!s7+3Q1lO2!{#1!s+/!#w40Hf0!$66$lo!#LH2LOSPp,3SPBp,3PLOO!$8:$7i2I!$8K%!}r%I!~8Gi2J!s[&!sO%J!sa%O;O4!s$7Q1?fpfofn!$Jv&O7ei2K4INCO!vA$Ki2L4OWS'!s4$L!#rl$n20010!s#$12!s/&!sF$<i2M3OWP!s3$M!sS=i2N1a!th$Ni2O3KP!t,%Oi2P3FR!s3%Pi2Q4ENV!s4%Qi2R3INC!s3$Ri2S3AGk!s3$S!s+$F!t;21!th5T3GA!sY%T!sS+1!sS;U3ZR!sS%U!sS'1!sS<V3ZH!sS%V!t$EW3ZS!sS%W!sSEX4FRC!sT%X!tVEY4STK!sT%Y!t&EZ3MI!sS%Z!sSE[3KX!sS%[!sSE\3F!v[&\!sSE]4ENV!sT%]!sTE^2df!s2$^i2_2p!$@f$_i2`2p!z4%`i2a2pW!s2$ai2b3Ok!yX%bi2c3s!s3&ci2d3m!s3&di2e2O!tQ%ei2f2s!s2%fi2g2m!s2%go").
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
  ltac2:(KReplay.run1z (kr_t_DInit2Call ()) [] "#&2=p%1p%2p%3p%4p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1S18g002;Q10Q11Q!sG%S19O1S1:pB1!t7$;p,2Stg002]S1<g003=S1=p,3ptrg003]S1>O2S1?O1Q1;Q18!s%%g004;S1@!s7+Q1@Q1<Q1=Q1>Q!sY%AO1g004[S1Bf<f;f:f8f7f6f5O7g006NS1Cp,3envp,1cf<f=f;g006iQ17g007OS1Dg007lS1EQ17p,2spO2S1Fg008V!v'294S1G!s4$!v1&HO1S1I!v1%O1S1JO2S1KO2S1Lp,2tpp,2loO7Q1Cp,5framep,1cp,1sf<p,1mf=!t?$g009YS1MQ1AO1S1N!sX$g00:9S1Og00;US1Pp,2Kx!s[%O4!sF%<lS1QQ1Pf=O2!s8%>CS1R!s8$!tI$Q1K!sR'?XS1S!s@$Q1Kg00A1S1Tg00AQS1Ug00BiS1Vp,2s8O1Q1TQ1UQ!s6%7!s626!s625!s624!s623!s622!s621!s620!s61raO1Q1MQ1UO1O3!s$5S1W!uY$Q!uT+Dp,1Sg00DAS1X!{81G!x$+Y!s,%Z!s,%[O2S1\g00D_p,4addrp,1P!sB%]!t,0!t&&F>p,2nip,2aip,2tip,2nop,2aop,2top,2p1p,2p2O8S1^!tp7Q!tk0GQ!yc%_O1S1`!tH%aO1S1bO2S1c!v0%g00GVg00HnS1dQ!s%gg00IMS1e!t?%fO1S1g!s2%hO1S1iO1S1jO1S1k!{K'!s$;S1lp,5jrestO2!ww,S1m!v^2!v}-g00IlS1np,1Sp,3jksg00KGS1og00KeS1pf9f8f7O7!v_5!sm-!vh$G!vh-!s%/`!ty7qO2S1r!#3T&UO1f6g00M>!tS%Q1oQ1pO3S1sg00NZ!s<3ti204dfinn01120000!s'$O4g00P6S1u!to8!tl+!s+%Y!t`1vO2S1wQ1rp,3mzvf=O4O2!s$5g00QPS1xQ1Ag00QiS1y!#6D$!t>&!y>$?g00S?S1z!sA%Q1>p,1PQ!{s6!s+/_!vG5O1S1{O4p,1O!|y%|Q!t>2f<O3O3g01H5S1}f3O1g01IiS1~f4f@f=!sB$K@S20Q1PfAf>O3Q!#4a$?O2Q!#4Y$@!#4Y+S21!xS&AQ1KQ1WO4S22!s9&BQ1\Q!}E%!s6$C!w&2!y]-!wr%f>f=f<!yS%!sX$DQ!xc1<Q1sQ1ti213df'!x<$1!x<,Q1BfEfGfFf@f?f>f=O7!#:n$!s+Yf0!#9~,>f?f=Q!#8tD?p,1m!v@$spQ!#8g%Q1OQ!#8]-@!|'&!vu$@O2Q1CQ21!|>,@!vi'!s90!vi'!s9+!#4B$^!sM2cQ!}w1@!w;D<f;f:!}h1@!w>29!w>%!|M3Q1uQ!{j/@!{j9!vF7@!v$$A!vF@A!vF/A!vF%!z@%A!#;s/Q22!u1,A!vH5A!vH6A!vH5A!vHD=f<f;!vH1A!vH2:!vHIA!vH7Q1xQ1AQ!}k6@O3O3Q1}f7O1Q1~f8fDfAO3Q!}\%EfB!}\+C!}\+D!}\/3!t}&E!}\,!|r'F!}\2G!u}DBfAf@!}\-H!uz2@!uz-!}U2IfKfJfDfCfBfA!}Ue!yk2B!yM$C!yk@D!yk/D!}3&3!x?,D!}35D!yi5D!yi6D!yi5D!vjD@f?f>!yi1!#5K2=!yiID!yi9!uw4E!uw/E!|d/E!|d2!tb-E!uy5E!uy6E!uy5E!uyDAf@f?!uy1E!uy2>!uyIE!uy5!|b=D!|b';!|b%<fHfE!|b+IfF!|b+G!|b+H!|b/5!t{&I!|b,6!s9&J!|b2K!u{DFfEfD!|b-L!ux2D!|b=MfOfNfHfGfFfE!|bc!yD3G!yD/H!|=&5!wp,H!|=5H!yB5H!yB6H!yB5H!vEDDfCfB!yB1!#4+2A!yBIH!yB7!u_'I!{}/I!{}26!tJ,I!ua5I!ua6I!ua5I!uaDEfDfC!ua1I!ua2B!uaII!ua3!{{=H!{{'?!{{%@fLfI!{{+MfJ!{{+KO2S27!vA&L!{~/8!t|&M!{~,9!s9&N!{~2O!u|DJfIfH!{~-P!uy2H!{~=QfSfRfLfKfJfI!{~d27!xk$8!wT,L!{a5L!x~5L!x~6L!x~5L!v$D!~?$!x~1!#3'2E!x~IL!x~5!{R'M!{R29!t;,M!uR5M!uR6M!uR5M!uRDIfHfG!uR1M!uR2F!uRIM!uR1!{P=L!{P'C!{P%DfPfM!{P+QfN!{P+O!#8M'P!v</!tt$Q!{J,:!s9&R!{J2S!utDNfMfL!{J-T!uq2L!{J=UfWfVfPfOfNfM!#8Jd!u\$O!xr11!}-'!{S3P!y#5P!y#6P!y#5P!v1D!}l$!y#1!~X3I!y#IP!y#3CQ2:!s|,Q!u;5Q!u;6Q!u;5Q!u;DMfLfK!u;1Q!u;2J!u;IQ!u;/!{:=P!{:'G!{:%HfTfQ!{:+UfR!{:+S!{:+T!{:4U!xY,!s6$V!{72W!uoDRfQfP!{7-X!ul2P!{7=Yf[fZfTfSfRfQ!{7e!tM$S!zz5T!xe5T!xe6T!xe5T!utD!}D$!xe1!~03M!xeIT!xe1C!wg,!u33U!u36U!u35U!u3DQfPfO!u31U!u32N!u3IU!u3,!zp=T!zp'K!zp%LfXfU!zp+YfV!zp+W!zp+X!zp4Y!zp2Z!zp2[!umDVfUfT!zp-\!uj2T!zp=]f_f^fXfWfVfU!zpjW!xP5X!xP6X!xP5X!uaD!|j$!xP1!}V3Q!xPIX!xP/!sr'Y!tv6Y!tv5Y!tvDUfTfS!tv1Y!tv2R!tvIY!tv'!zF=X!zF'O!zF%Pf\fY!zF+]fZ!zF+[!zF+\!zF4]!zF2^!zF2_!ukDZfYfX!zF-`!uh2X!zF=afcfbf\f[fZfY!zFj[!x;6\!x;5\!uND!|,$!x;1!|q3U!x;I\!x;,C!w=,!t`3]!t`DYfXfW!t`1]!t`2V!t`I]!t`%!ys=\!ys'S!ys%Tf`f]!ys+af^!ys+_!ys+`!ys4a!ys2b!ys2c!uiD^f]f\!ys-d!uf2\!ys=efgfff`f_f^f]!ysj_!w}5`!u:D!{F$!w}1!|23Y!w}I`!w}'!sn'a!tKD]f\f[!tK1a!tK2Z!tKIaO4!yH?`!yH'W!yH%Xfdfa!yH+efb!yH+c!yH+d!yH4e!yH2f!yH2g!ugDbfaf`!yH-h!ud2`!yH=ifkfjfdfcfbfa!yHj!{IE!z^&!wh/!{L3]!whId!wh%C!vj,!sl0^!slIeO4!xT=d!xT'[!xT%\fhfe!xT+iff!xT+g!xT+h!xT4i!xT2j!xT2k!vSDffefd!xT-l!ub2d!xT=mfofnfh!~|$e!xTjg!y{>!w1>h!w1?g!w1'^!w1%_fkfh!w1+lfi!w1+j!w1+k!w14l!w12m!w12n!w1Difhfg!w1-o!ub2g!w19g01LWfgQ1T!uV$z!$5d$!tn&EQ17Q1LO2S2;O4!uq4qO3O3S2<fsfpg01N5fgfqf8f9O4f7O6Q1~Q!sC%O3p,5L_ownp,1cfsftfqfr!#{:/fdf0f7f6O<Q!$6d/s!sP4O7!#qT-fs!su%Q1LQ1NO7!|h$!sf-tfrfs!sf?tftfu!t1$!#r6%BfsfuftfnfmflfkO7!#}D/vftfu!sv?wfwfx!sI$!sv$g00W4S2=!si-xfvfw!#~/E!#jE$v!#sz+S2>Q1!#q+3vO4S2?!s?$!y}$vO2S2@!s6$!z'$v!z',S2A!#3~+v!#\O+B!s<0!z7%S2C!s<-!#C45v!#<S4v!zdDqfpfo!#6D0v!zg2n!}KIv!#JA+S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2f1Q2=Q2>Q2Ip,7L_trans!w',!w,&y!w/,fep,6L_mono!wv&x!sE-LQ1NQ1Mg00WOS2JO1f0g00Xd!|G$KQ1>g00YBS2Kf0Q1FO2i221zpB0122g00Y^S2L!$0M&!$96$2M!$3{&!s%/!sB&N!s,%O!s,%PO2S2Qg00ZFS2Rg00ZbS2SQ2MO2S2TQ2KQ2SQ2PO2Q2RQ2Sg00[@S2UQ2M!s<$S2VO2!#5i$S2W!s/'X!s^'!sl$Yg00[]S2Zg00\9S2[!sc%f1O3pB0000i232Ha!uG$3S2\Q2YQ2Z!si'!t-+pB1!sF$]Q2LQ!uX&2Q2OO1S2^O1S2_O2S2`Q!u+,_!u+'Q!u#&!sH$a!u#,b!s/'c!tB'!tj%_!tj,!td'd!td1a!td3ef1g00\]S2fg00]7g00]]!uz'O2Q2TeS2gO1S2hQ2bf4Q!s3%iQ2W!xU$Mg00^>S2jO1Q1<Q2jO1g00^jS2kQ1>f1O2S2lg00_HS2mQ1>!sE$_fS2ng00`JS2o!s;'a5S2pg00aTS2qQ2qg00b4S2rg00bTS2s!yf%c?S2t!s1&bS2u!tS$3O2S2vg00dES2w!s9$JO2S2xO3g00dhS2yQ2vO4g00eOS2zO7g00eoQ!tK&Q2rO2S2{g00fQf0f2Q2fQ1@g00gCS2|O2g00gcS2}!s;%h=f0f!v:$|O3dg00hiQ1>Q2Sf1O3O4S2~i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wz$7!sr$KQ1Df0!u=$f0!wz$127!|U%1i287__arith!sf$8i297__sat67!s7$9i2:!s7&5!s7$:i2;!s7&4!s7$;!s='<!s=&6!s7$<!se%Q2;g00iHO6!w/%k;Q1MQ!~?%O2f0i2=1H!t{$=i2>1x!s1$>O<O;Q2=Q2?Q2Hg00lT!#7B/yfvfag01OjQ1Pfm!s?$!s;$=f<g01QKfmf>O2O8O7!sl$@Q2Gf!sw%AQ2Ff:!s1$BQ2Ef9!s1$CQ2Df8!#=;$g01SAS30!vW&!tv$S31Q1\O2!s:$cf1O2O2S32Q!sL+2f1O2!#7M/!sS&!$,#2{O2S33f!#6_$34g01S[S35fqf3f2g01UZS36Q1AQ1AQ30Q1C!sl$\g01V:S3!x?$1>f0O3S38!t1$g01VWS39!s@/:Q1c!}$$!sh'!tS1!s`&Q3:Q1wO2S3;!#G_$2KQ1r!sD/33!#8Z'3<i2?2iv!wf$?S3=!to&!uu%4f3O2!s`-f4O2O2i2@2j!sX%@!uI$!$O{%Q3<!sa,6f5O2Q!uP+1O3S3>!sn&9!s;/?f6O2!#3y&f0!sq'!vB,!sk+!#BN'!x'$4S3@O3S3A!s{1Q!s<%B!vIB!s\'B!vI$!vF0!sA,!vF/CQ2QQ2XQ2\Q2]Q2`Q2cQ2dQ2eQ2hQ2bQ!#5E+!s%8TQ2jg01DhS3Dg01ETS3E!zS%F=S3F!sJ$jO2S3GQ!s?$Q!s:&iO2S3H!s4'eO2S3I!$D#%FfS3JO2S3K!t,%Q!s/?D!s}1kO2S3L!s:'!t-+dQ1eO1O2S3MO3O3Q!t-%N!sk'!s/b!t[5L!td1hO2S3O!s:1gO2S3PQ3MO3S3Q!td+!u`F!uU/QO3S3R!uH+S!sS4!w=+OQ!w#%!sP&T!s}=OQ!vD0U!sP'!t'+U!s/4T!s/-MQ2j!$S_8!s$?!#</+10iS3V!tX$!s+-!#<A$6O2S3Wf4g011GS3XQ1>O1O4f2!sL08O2f8Q!sD+O4f1!sr67!sL1f3!s>&5O2S3YO4O4Q!#=L'11eS3Z!#;z+pQ2q!s%$rg01W4S3[!sB:<DS3\!sB7Q2n!s=9s!tp$t!s+$u!s+$NO2S3]Q!#=s%[O2S3^O3S3_Q2y!sJ&!#DY&2S3`O4Q2zO7!t/B!s]%4O2S3a!sn$!t@$!t5,bO2S3bO3S3c!sw&O7Q!u]9Q!uXX!tO%IO2S3dQ2yQ!u/J!t|0d!t|'vO2S3eO3!ty-!w<\!s|,qO2S3fO3!tmd{O2S3gO3S3h!tp+O7O7g012IS3iQ2qO1Q!yw9!w;;!yVGv!w,'2!y5+jO3S3k!uH$d!uHIhQ!#Dp%!vy+!t~u!t`&_!t`Ic!t`R!zGG!~T$l!x',!|f,4!#AR$x!yt+!uwx!w+$3]!}sI!}b2!$Y|0!#P;$!$Yc%3mO2S3n!{&&d!vQi!t{&l!v-4!xh]!|lP!xh,O8!s$,Q2{Q2~!#K=$!#K1$!#K$$!#Jx$i2A4__x2!s4$Ai2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__x5!s4$Di2E4__x!sl%Ei2F4__x7!s4$Fi2G4__x8!s4$G!wQ$!s%7!#Cy+Df4Q1[O2!#MX$Kf3!s9&b!#Bk$!sP+f7!sH07Q1vO2!#CT-!s:$q!so27Q1{!#C^&O!#Ib,1f2O2f!#Fj%1Df8!sN$!#J3$!#J0-3O2Q1Df6!tq$!sT+6!tm$!#Iw$Q2Kf8Q1Df9Q1J!se1;!s{%!t4/3mO2f;!sq-<!sJ%:!s^/6!#<v$!t&%9!#GY-!s+D127!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0!#LG1Fp,2lop,1Sf8f9f?f@f7f=f>p,4LOSPp,4PSEPp,3PLOO>!#P{$!#P1$!#PN$!#PZ-!#PO/!uQ+9!uM$!#I[42f1O4S3oO3S3p!#I[2!s<$qf9O2O2ei2H3Hxy!yv$Hi2I1!s1%I!#Q'$!#OQ$i2J1pn200112J010121122122i2K1!#Z?$KfqfBO6O4i2L2H!{i%Li2M2H!#S}$Mi2N1n!s1$Ni2O1A!s1$O!ta'2Q34g01WX!#O[$O3!wN4N!s+$OQ2=!#`[%w!#a_5w!#a_&S3r!s<-!#abCrfqfpO7O4S3s!st0!#ae/o!#ae8S3t!#ah2wO4S3uO2S3vO2S3wO2g01Y7S3xQ1Pfnfz!u4+fNf>f=f0p,1Sg015DS3yg015dS3zQ1^!#6_${g01AbS3|!xg+!sd$3y!$pGR!s%=lO1!s$QS3}O1S3~O2S40Q1\O2S41!tk$cp,1SO2S4!}s-\!sH&3Q42!v'$Z[S44Q41Q42Q!s<$g018nS45!y$&2KQ1>f!#_M$!s4&!#OY$8PS46Q2K!zX%O1!zl/S47Q!t[$g019SS48!#6$51D!t#/!s1:D!tT'f!tC%:9!tN+:\Q31O4O2i2P1m!sW$P!{=%S49!yo%1S!s_%!u~%Q3~Q1[g01;@S4:g01;eS4;!t_,3y!x7$!tW84;!sp%Q3yf0O1O2!u^'<Q3}Q1[!sD&1[O2O<OBS4=!w1%!s>'!w:$>O<Q46Q42O1O6!#T8K!#My$!#MI&Q2l!#Kp&!#D[`3^O3S4?Q2yQ4?!#?pM2vQ3bO3S4@!#Bw2!#=%?!vZ$!#6'&0!#LH$4AQ4A!#9#'0!#KN$4B!ye$!#a@'!x&$1!#79LO4!}R2{O2S4C!#^`$42O2eQ!}u+4!#8v0O2S4DQ2KQ33!|H'E!|H-!sR4FQ!sF$44Q4DQ4EQ!s7$Q!|H=!{{'Q4!$zf0!#5l0!zp&!t:2G!yR&E!yRP!yU5!#Rs-2O2S4Hf1!#Rv+S4I!yt,!#Khr3jQ3gO3S4J!yP0S4K!z6K!#FY&j!z3+S4L!#Eh_!{g%!sw+Q4KO7!#E4B!s+$A!v~&!#BW+!#@~$0!{6-3m!#BX&S4M!sP0!#DE+Q1Df2!#PC$4N!sS%!#A&4!#@^1!#53$4PSEPO3S4O!|'V4C!#g624EO2eO4O:Q2=Q3rQ3wQ!#;k,!#=e$fJ!#;j$Q1cQ3yQ3zQ1mO1O1S4P!|c,1D!sE&1lO1S4QO2S4R!#5X%S!sG$cQ1cO2S4T!#DJ,!s<$XQ1ZO1S4UO2S4V!sZ&WQ!sO$44Q4SQ4TQ!s7$!|tBRQ4VQ!#9l^49!tu%!#7f&cO2Q4QQ4UQ4:Q!#9'K<Q1lQ4U!sk&4U!#8k&X!#8k%!#8`'T!#8`~!#8`G4@!#Po%!tt$3S4Y!#8hM!#8Z$4@!#8ZUQ4B!tA$!#8X'4BQ4B!#8OiQ1cQ4PO2S4Z!#8N%T!#8N0R!#6f3[Q2KQ33!z`&\!z`+4V!sQ4]Q!sF$44Q4[Q4\Q!s7$!zWHX!#8M=!#88'\!#88a!#7qD!#6:bY!#6:0!sSAJ!y92!#6dO!#6=,!#6@%bO2S4^!yQ$!#6H&4NQ4^!#6?8Q!#5{XZ!#5{3\!#5{-sQ3vf8!s1$tQ3uf!#Oc$!#Tc$w!#8X$Rf0Q1rO2O2fC!#GO$!sG$}Q1:f|g01[CS4_f1O1O1!#Kx$Q!s5'O3g01\US4`!sU%g01\nS4aQ1P!sP13Q3iQ19O1S4bO3O1Q!sX'Q!sS$f}Q4_f2!sO$!sG%!v=%!tX/!sI+!tS-!s5$O3!st2!sF1!sx'!tA3~Q4_f3!tA4!t?,{!sG'!t?-3!t?B3!t?>|Q4_f4!uZ6f0!sN%p+01@!sK'!tC-4!tCB5!tC=p+01BQ4_f6!tF4g01]kfu!sH$f~Q1w!%>a,!%>g-a!#O014cfEfD!#8Vf!#dJVw!s+$SO2S4dg01DAS4e!#C,+!#31'!~EAd!#e+,vQ3eO3S4f!~S'8!#8fD2RQ2S!#A|&2S!~L&vO2S4g!~81!#AK32P0O2!~EM!w,=!$4+'6O1S4hO2!$3y+!s4%!$3y,4hO2S4i!$3y'4j!{R&!$3v-4h!$3v2!$3s/!se,!uP$3Q2hQ4j!xW$bf7Q2gO1!#},0!#ws1P!#yc0fO2!s7'M!#xV%!#yf'!#wV&!#J-1!s+&!#I}$!#us'3O2!#vM,4Hf3!#vf-!z'a!#k8$HO2S4k!#kO3YO2S4l!#kMN!zSAlQ4eg01GRS4mQ!{Q,MO2S4nQ11Q2^O1!t:i!{a,gO3S4oQ2yQ4k!|RP!#Bo%f!#Bo&c!#Bo$p!sq$!u6$4nQ17!#uW+!#j0E!#<<$!s+$BQ!y_+2Kf1!#KG%!#f`$2Rf3Q2a!#<>&f3!#Kj&Q1Df3!}>$!t^$!zq1!#e~=f0!#eS+!#A%0!#eN$3SPB!#eM%!$6X$8i2Q!$6i%!}v%Q!~&Gi2R!s[&!~Y%R!sa%Q35fuQ1wQ4cQ!$4#$!$290!sA%O2S4q!$2>$3;!#Zx%!$2194qQ!$1v'?!$0C%!uq%!$1j+!$02Gp-0p-0!wP,!~:<O!~C-!$'Y+!sM-R!~82!~:;!s+%Wf6!$%<,2!~G&4!~G0!~e,!$%P0!#UhQ!#}'\4lQ3^!#UA1!s^A3`!#3J+4lQ3b!#~\/!tnOg01<hS4r!sB7f8O6!tVG!#;7'S4s!$$+_2vQ3fO3S4t!#WL1!tm99O6!$#Q$!#x?`]!vj,3l!#{R~!wt$!#5x$l!xUH!xO,!#[P%!#~Vj!tT%!#}$+!#M,_p!ws2s!#zY+!#7KL!s+$C!s+$D!s+$Ei2S4__p!#k-$Si2T4__p!#4\$T!#3U;!#z,-3!#\f$!$CC$f2!s9&!#z,/f6!sA+0!#BT%uO!#z%/0!$/P$4vf1O2f7O!#xy'5Q!#y6$!#xy-4Nf5!#]|'5!#^N$!sW'!tM&{!sl%!#OE/4!tI&!#7C$!si&f6Q4wO!#y#@!#xsHS!s+$Tf0!#{$$3!#;'$!#:>/f9O2!#y+2!sG17!#y17!#:,$!#y1N4qQ!#xf'q!#9H%e!xC$!$JW$!#xM/!#xH8U2a!#E+$UfufFO6O4O:!#u^%4q!#KJ%O4f0f7!#VL~!#5=W4f!|:0S4x!#4JAjQ4eQ4t!~T6!tL9!swJp!sw+!#W=O!{|%4u!|b%Rf1Q4v!|=-4g!#WA$R!|`$Q4g!#CR$!#fa9f!#lc0f=O3!ydM!#T|,!#RI'7O1O1p+01C!s4+!#RH4!sE/!#RG=AQ4_f8!#VC>!sL0!tE$D!s4+!tE8D!sy3!#Sf:9!#VG<!sJ0!#U,,9!#U,A9!tEA!v0$:!#VMA!sK+!uc$F!s4+!uc8GQ4_f;!tDAEQ4_f<!uc52=!tC,!sJ+1S4y!uF,!s8&z!ui>!t#/S4{!tN6!u9$=O!#Ws5_M!sO$yp+01H!t>+Q4zf1f7O6Q4{f1f7f0O1O1i2V1X!|4$VO4i2W2W'!s4$Wi2X2E!s2%X!#4}'11000!#4}$0!s#$!{5$Ui2Y2AW!s2$Yi2Z2W!#;<$Zi2[1E!s1$[!siC!sL$!$7Z$KQ3ueO4!s$%i2\2D!t%%\!s:'!s$%Q1Bfvfxfw!$h@$fnO7ei2]3FR!u+%]i2^4ENV!s4%^!tO20!tO2Ki2_3MU!#bV$_i2`3GD!s`%`i2a3GA!s3%ai2b3ZS!s3%bi2c4FRC!s4%ci2d4STK!s4%di2e3MI!s3%ei2f2WM!s2$fi2g2M!uf%gi2h2SW!s2$hi2i3IN!#?&$ii2j3AGk!s3$ji2k3GD!s3%k!#9Q,!vg4!$]P$l3GA!sS%l!w<?!sS%m3ZR!sS%m!sS'1!sS<n3ZH!sS%n!t$Eo3ZS!sS%o!sSEp4FRC!sT%p!tVEq4STK!sT%q!t&Er3MI!sS%r!sSEs3KX!sS%s!sSEt3F!v[&t!sSEu4ENV!sT%u!sTEv1!y,%!$]I$1i2w3pH!yd%wi2x3pP!s3%xi2y3p!}k&yi2z2df!s2$zi2{2p!#?|${i2|2p!$0=$|i2}2p!t'%}i2~3mk!sc%~i302O!to$30i312s!s2%1i322m!s2%2o").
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
  ltac2:(KReplay.run1z (kr_t_DInit2Call ()) [] "#$Ftp%1p%2p%3p%4p'2p,2Stg0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$%S16O1g002;Q10Q11Q!sA'pB1000g002]S17g003=S18g003]S19Q19O2S1:O1p,3envp,1cf2p,2m1g00A1S1;Q18p,3ptr!sR$g00S?S1<!s9+p,1Pg00DAS1=!t{294S1>!s4$!s++>!s2'!u;&?O1S1@!u;'!s$/S1AO4p,1OO3S1Bg006iQ16g007OS1Cg007lS1DQ16p,2spO2S1Eg008V!vR1!t-$F!sz,GO2S1HO2S1Ip,2tpp,2loO7p,5framep,1cp,1sf3p,1m!u}$!t,$g009YS1JQ1:O1S1KO7g00:9S1Lg00;US1Mp,2Kx!s[+O4g00?XS1NQ!sA$m1p,1Sg00F>p,2nip,2aip,2tip,2nop,2aop,2top,2p1p,2p2O8S1OO4Q!si,Q1Cp,1SQ!w-0@O1S1P!uU'QO2S1RQ1;g00AQS!tA$GVg00HnS1TQ!s%gg00IMS1U!tA'V!s,%WO1S1XO1S1YO1S1Z!x?5!s$1S1[p,5jrestO2Q1JQ1SO1O3S1\O4g01_kf5O1g01IiS1]f6!uw$f7O3g01K@!v0'f8O3g00<lS1^Q1Mf!z^%>CS1_Q1Mf:!xL$Q1H!ve'f;Q1HQ1;Q!v7$BiS1`p,2s8O1!s;%Q!s6%7!s626!s625!s624!s623!s622!s621!s620!s61raO1!v0,!s$5S1a!uG+<!y'8!|z%!|q&b!s,%cO1S1dO1S1eO2S1fg00D_p,4addrp,!yY%S1g!t$+=!sB0g00Ilp,1Sp,3jksg00KGS1hg00KeS1ig01a`S1j!sD%!t['d!xY$2S1kQ!sA3!tv/!ty,l!y6/mO2S1n!s`:>Q1lO1S1o!sX+2S1pO7S1q!u8+>!v:$!u;-!si$>!tH1!s%+PO!zd52S1rg00NZ!tQ'hQ1iO3S1s!~?$P6S1t!t38!t0+!s+%b!s|3uQ1rp,3mzvf?!{V$c7Q1:g00Qi!#6W$!sy&Q1BO3S1v!{>$QPQ1:Q1vQ1v!{n$LWf@!yN$:Q1<Q19Q19!{W&DQ16Q1IO2S1wO4!sV$S1x!|A%Ag01cUf@Q1Bf:f0O4f9O6Q1]Q!sG+O3p,5L_ownp,1cfC!s=%BQ1BQ!#64-f@f0f9f8O<g006NS1y!#99,C!sV5!#6d0fC!t#-IQ1KO7O2Q!sj0DfC!sjBDfD!sj%C!sj'g004[S1zfDfE!sc$kQ1nQ1pg01eKS1{O7f0!t1-F!sL&!t1=GfG!t1%F!t1-W4S1|!sm-HfG!sm5!uC$!#9M1Hp,1m!sx$sp!ss$S1}Q1yQ1LQ!#99,fGO4S1~!s?$^Q1MfGO2S20!s6$_!s6$!#5/+S21!s>$!{X$GQ1HQ1aO4S22!s<0fQ1gO4S23!s<-!#3=$OO4!sP0RQ1\!s90!{C2q!sV2rQ1sO4Q1tQ!{;/GO4O2!s$%S24O2S25O2S26O2S27O2S28O2S29O2f1Q1|Q1}Q29p,7L_trans!vM,!vO%!wG%!vT+fDp,6L_mono!wD&H!sH1IQ1KQ1Jg00WOS2:O1f0g00Xd!|2$HQ19g00YBS2;f0Q1EO2i201zpB0120g00Y^S2<!}|'!#4G$2=!#3A&>Q1oO1S2>!s>%?O2S2@g00ZFS2Ag00ZbS2BQ2=O2S2CQ2;Q2BQ2?O2Q2AQ2Bg00[@S2DQ2=!s<$S2EO2!#C#$S2F!s/'G!s^'!sl$Hg00[]S2Ig00\9S2J!sc%f1O3pB0000i212Ha!u5$1S2KQ2HQ2I!si'!t-+pB1!sF$LQ2<Q!uF&2Q!u>'MO2S2NQ!u%,M!u%'Q!t|&!sH$O!t|,P!s/'Q!t?'!tg%M!tg,!ta'R!ta1O!ta3Sf1g00\]S2Tg00]7g00]]!uw'O2Q2CeS2UO1S2VQ2Pf4Q!s3%WQ2F!x@$Jg00^>S2XO1Q17Q2XO1g00^jS2YQ19f1O2S2Zg00_HS2[Q19!sE$_fS2\g00`JS2]!s;'a5S2^g00aTS2_Q2_g00b4S2`g00bTS2a!yQ%c?S2b!s1&bS2c!tS$3O2S2dg00dES2e!s9$!}l$fO3g00dhS2gQ2dO4g00eOS2hO7g00eoQ!tK&Q2`O2S2ig00fQf0f2Q!v'$4;S2jg00gCS2kO2g00gcQ!s8$h=f0f!v<$kO3dg00hiQ19Q2Bf1O3O4S2li224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!w|$5!sr$;Q1Cf0!u?$f0!w|$125!|B%1i267__arith!sf$6i277__sat67!s7$7i28!s7&5!s7$8i29!s7&4!s7$9!s=':!s=&6!s7$:!se%Q1wg00iHO6!w1%k;Q1JQ!~+%O2f0i2;1H!t{$;i2<1x!s1$<O<O;Q1|Q1~Q28g00lTQ!#Hj2fGfCg01OjQ1MfF!sB&!s>%?f>g01ekfFf@O2O8O7Q1|Q20Q27f=!s1$1Q26f<!s1$2Q25f!t;$23Q24f:!#<q$g01SAS2m!v]&!t|$S2nQ1fO2!s:$Rf1!#5n$oQ!sL+2f1O2!#Bk0!sS%!#?B2AO2S2pf!#6X%qg01S[fJf3f2g01UZQ1:Q1:Q2mQ1y!sf$fg01V:S2r!tk%f0O3S2s!t'$g01VWS2t!s@/uQ1R!}&$!se$!tJ1!s]&Q2uQ2p!#8&&vi2=2iv!wC$=!tI&!uI%4f3O2!s[-f4O2O2i2>2j!sU%>!t{$8!tM%Q2v!sa,6f5O2Q!u&+1O3!sk&t!s8,f6O2!#3O&f0!sk'!un,!se+!#AR'!wQ$4S2wO3S2x!sx1Q!s<%y!uu?!sY'y!uu+Q2@Q2GQ2KQ2LQ2NQ2QQ2RQ2SQ2VQ2PQ!#4P+!s%8;Q2Xg01DhS2zg01ETS2{!yV%F=S2|!sJ$YO2S2}Q!s?$Q!s:&WO2S2~!s:1VO2S30!s4'UO2S3!#JY%g01FfS32O2S33!tC%Q2z!sd'!t%2XO2S34Q!sb%Q!s[%5!s[&!s/5!sm,!sd%ZO2S36!s:&34!s='TQ1UO1O2S37!s}-8!sk3!s`+!uR+30Q37O3S39!s^+!tQ'!sd'!uI5!tO/!s_-S3:!us=~!uh1;!ti?!u;0<!tU'!t''!s8,!s/+;!s/-JQ2X!#O:8!s$/!#:c+10iS3=!tQ$!s+-!#:u$6O2f4g011GS3>Q19O1O4f2!sI08O2f8Q!sD+O4f1!so67!sL1f3!s>&5O2O4O4Q!#;z'11eS3?!#:P+^Q2_!s%$`g01W4S3@!sB:<DS3A!sB7Q2\!s=9a!tm$b!s+$!#<N$lO2S3BQ!#<I%eO2S3CO3S3DQ2g!sJ'!#PW%2S3EO4Q2hO7!t/B!s]%4O2S3F!sn$!t@$!t5,QO2S3GO3S3H!sw&O7Q!uAX!t8%FO2S3IQ2gQ!tpJ!te0I!te'AO2S3JO3S3K!te+O7g012IS3LQ2_O1Q!wo9Q!wj9!wNHd!u<'2!w,+MO3S3N!uF$I!uFIKQ!#A>%!vl+!t~u!t`&D!t`IH!t`R!xVG5O2S3O!x%,!z^,4!#=p$fO3!tl'!uww!w+$3B!{kI!{Z2mO2S3PO3!xD0!v5b!t_&O!uj4!xL]!|NP!xL,O8!s$,Q2iQ2l!#GE$!#G9$!#G0$!#G$$i2?4__x2!s4$?i2@4__x3!s4$@i2A4__x!sP%Ai2B4__x5!s4$Bi2C4__x6!s4$Ci2D4__x7!s4$Di2E4__x8!s4$E!w5$!s%7!#@U+Cf4Q1eO2!#I`$;f3!s9&Q!#?g%!sM$f7!sE07Q1A!#T'&!#B2+1f2O2f8!#E,&f8!sL$!#Ea$!#E^-3O2Q1Cf6!tE$!sT+6!tA$!#EM$Q2;f8Q1Cf!#LQ$!se/;!s{%!t40mO2f;!sq-<!sJ%:!s^/6!#9{$!t&%9!#Ca-!s+D125!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ef0!#Gu1Ep,2lop,1Sf8f9f?f@f7f=f>p,4LOSPp,4PSEPp,3PLOO>!#LW$!#Ke$!#L&$!#L6-!#L'/!uQ+9!uM%!#Ec32f1O4S3Q!#FZ2Q3QO3f9O2O2ei2F3Hxy!yD$Fi2G1!s1%G!#LY$!#Jy$i2H1pn200112H010121120120i2I1!#Ul$IfJfDO6O4i2J2H!{7%Ji2K2H!#OS$Ki2L1n!s1$Li2M1A!s1$M!zK'oQ2qg01WX!#K-$O3!wH4L!s+$MQ1|!#[^%H!#\J5H!#\J&S3R!s<-!#\M4S3S!s\0!#\P$S3T!#\S2HO4S3UO2S3VO2S3WO2g01Y7S3X!#^b&m1!tY+fCf@f?f0!#q>$15DS3Yg015dS3ZQ1OO1O1S3[g01AbS3\!x-+!sd$3Y!#p3R!s%=[!#h33!s$BS3]O1S3^O2S3_Q1fO2S3`!tk$Rp,1SO2S3a!|Z,f!sH&bQ3a!v-$Z[S3cQ3`Q3aQ!s<$g018nS3d!xM';Q19f!#ZJ$<!s4%!#KK$8PS3eQ2;!y}%O1!z9/S3fQ!t[$g019SS3g!#4s51C!t#/!s1:C!tT'T!tC%:9!tN+:\Q2nO4O2i2N1m!sW$N!zb%S3h!#nH$1S!s_%!u~%Q3^Q1eg01;@S3ig01;eS3j!t_,3Y!x7$!tW83j!sp%Q3Yf0O1O2!u^'kQ3]Q1e!sD&1eO2O<OBS3l!w1%!s>'!w:$mO<Q3eQ3aO1O6!#P&K!#J2$!#Ij&Q2Z!#H?&!#C2`!#GD$nQ2gQ3n!#>GM2dQ!#Fp$o!#AN2!#;t?!sa$!#5J&0!#Ho%pQ3p!#8F'0!#Gu%q!ye$!#\;'!x&$1!#6XLO4!}R2[O2S3r!#YU$3aO2eQ!}u+3!#u612S3sQ2;Q2p!|H't!|H-!sR4uQ!sF$3cQ3sQ3tQ!s7$Q!|H=!{{'Q3l!sr0!#VF1!zp%!t:2v!yR&t!yRP!yU5!#O?-2O2f1!#O?+S3w!yq,!#J<r3MQ!#KX$x!yM0S3y!z3K!#EI&M!z0+S3z!#DX`n!sw0Q3yO7!#C|B!s+$?!xP'!#As'!#@B$0!{3/m!#At&S3{!sP0!#C5+Q1Cf2!#Nm%|!sS%!#@F4!#?z1!#50$4PSEPO3S3}!|$V3r!#b$23tO2eO4O:Q1|Q3RQ3WQ!#;k0!#=2$fB!#;j$Q1RQ3YQ3ZQ1\!#9y$~!|c,1C!sE&1[O1S40O2S41!#5X$4!uk%RQ1RO2S43!#Ci,!s<$=Q1cO1S44O2S45!sZ&6Q!sO$3cQ42Q43Q!s7$!|tA41Q45Q!#9l^3h!tu%!#7f&RO2Q40Q44Q3iQ!#9'KkQ1[Q44!sk&44!#8k%47!#8k%!#8`&43!#8`~!#8`G3o!#OF%!tt$3S48!#8hM!#8Z$3o!#8ZUQ3q!tA$!#8X'3qQ3q!#8Oi!zG$~O2S4!#<q$!y`$!#8N,41!#6f24:Q2;Q2p!z`&;!z`+45!sQ4<Q!sF$3cQ4:Q4;Q!s7$!zWG47!#8M=!#88&4;!#88b!#7tD!#6=`!y9&M!y9Ix!y92!#6gO!#6@,!#6C%QO2S4=!yQ$!#6K&3|Q4=!#6B8Q!#5~W4!#<u2!x_$!#5~+SQ3Vf!s1%TQ3Uf9f8O4!s$%i2O2DW!sv$O!s:'!s$%Q1zfGfH!$,R-Q1{O7ei2P3FR'!un$Pi2Q4ENV!s4%Q!#H1$n2111000!#O'$0!s#$!t0$Ii2R3MUO!s3$Ri2S3INC!s3$Si2T3AG!$$J$Ti2U3GD!sz%Ui2V3GA!s3%Vi2W3ZS!s3%Wi2X4FRC!s4%Xi2Y4STK!s4%Yi2Z3MI!s3%Zi2[2WM!s2$[i2\2MU!s2$\i2]2SW!s2$]i2^3ZRk!s3$^i2_3ZH!s3%_i2`3KX!s3%`i2a3F!sM&ai2b4ENV!s4%bi2c1!ss%ci2d3mk!tL%di2e2s!sJ%eo").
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
