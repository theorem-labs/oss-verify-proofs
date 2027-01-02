(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [lane P sm]                                    by p04                     , then edited by                             (client swap + choice program + leaks; see its header). *)
(* [    port, ctx20; fl:                              ] driver edits by                                   nu4 (atexit block,                , bad_return 78, __cxa_finalize defined): see its header. *)
(* [comment removed for export]







 *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls StdioFiles Startup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMalloc_iface F_allocinj RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_RDriver_kit () := KReplay.lz_vm "##eHK47Corelib4Init5Logic2ex01I!s@19Datatypes4list00I45stdpp9bitvector;definitions2bv00!t',7Numbers7BinNums1N02!sD=8positive!sKI3C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib4Step8rw_cellsC:!sqZ4D17b2DU5DUImg5pseg!ssk;PREAD_STAGEK!w\A2I!v%_5Cells4cell00K!spk5!we\2DU7RunDraw:P!uu$_LEN!uyB1C!sF+5Lists7ListDef6repeatC!zv@7Z_to_bv!zy>Z01C56Stdlib6ZArith4Znat5Nat2Z3inj!sE36BinInt1Z6to_nat!t'@2C!}I78eq_ind_rI!sb?0I!~,9q00!tb=of!tb1!s`2!uc:Z2Nat2id!xK\6Common!xO+atop_range!u;83and!u<>2le!#31F1!#31_8RunConst4ATOPI4!tZ&9micromega:ZM!s1';!to%!t1$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#8E<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op203K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool!#;C-!sF81!t@A=!t@0C!y7<4find!#6_f<!#6_+_Z!uR<3nat00C!sE;6length!t}+!#7#$4List=!#6|$_!sH'!}b+Classes9MorphismsNReflexive_partial_app_m!sF&!sa?:respectful!sM-Program6Basics4flip!sD=impl!uu<6option00I4ELinuxProcessSemantics?!s<2<MemImageType7Segmen!v_0!u:5@r!uu,roper!sS?I!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?Relation!s6&>flip_R!sWNimpl!sW?!tg,?eq!uk&!u;;!t'3<eq!tZO8symmetr!t$JS!sT%ic!#9,_7InitMem?!#E;&_image0!#?p@;bv_unsigned!#;==t!sB<3add!#?276!#?2$!#3[5;Zify!uv&7rew_iff!t-=max!sjB9and!}o%!sOB!ta$ff!sLB5mkrel!#AV8iff!{+$!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!so?@!#B[$_!#DF$_eq!uS87iff_sym!#EM=7inj!wt7!sI-9is_nonneg!xA<8max_spec!#Dv8or!#@XA2!#@:E8!sJF5!#>YD2!#>YH!spF!#>|<!#8=&!uMG7!sJF3!sJF1!wA85False!#IV94True00!#4R_5Frame7outside!#Qoc7Startup<pcrt_writtenC<!s|b;RD!sL$_kit7CANSEC29InitFacts>stage_rw_bytes!#4f<pow!sC<>pow_po!|8D:pow!sJ&!yxE7!#Ns=N00!v6~acts6zscanNC6!t4,!t,36images5UbsanC!s+$_seg!vg%_0!|1>3nat!#ZD-!sE71!vd<4to_N!wo=sub!sa=of!sa/N!sD+Nat1N2le!#5`73N2Z6inj_le!#8-C!#G-/!#Pa<!#]|>Z03!tU<!#75+!#6Q?3!y4~acts=zero!|C+!tY6!#R2:!#7#D5Psatz06!sOK2!tLN1!s{K4!}U>3Pol!sp8!#7;26!#9cH!#R0E4".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation pph := DUImg.p_phdrs.

(* ================================================================== *)
(** ** §1 Bridging *)

(** the model's [msys] step served by an [enode] spec *)
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Lemma implM_of_enode : forall {A} (n : node) (pl : resp -> option A) (P : A -> machine_state -> Prop) (s : PState) ms,
  impl psegs (at_node psegs) (enode n pl) (epost P) ms ->
  implM psegs (msys n pl) s (fun a s' ms' => P a ms' /\ s' = s) ms.
Proof.
  intros A n pl P s ms H. unfold implM, msys, enode in *. cbn in *.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|]; cbn in *; [|exact Hk].
  eapply evt_mono; [exact Hk|]. intros ms2 HQ. cbn. auto.
Qed.

(* ================================================================== *)
(** ** §2 The initial stack image at an arbitrary memory *)
Section Pieces.
  Variables (sp : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (m : mem).
  Notation usp := (bv_unsigned sp).
  Hypothesis IMG : bytes_at psegs m usp (pimg sp argv envp uid hw draw).
  Hypothesis ROK : launch_ok RL_la sp RL_top argv envp RL_execfn.

  Lemma stack_pieces :
    bytes_at psegs m usp (le8 (Z_to_bv 64 (argc argv))) /\
    bytes_at psegs m (usp + 8) (u64s (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0])) /\
    bytes_at psegs m (auxv_addr sp argv envp)
      (u64s (Startup_B.pauxv RL_la hw pentry uid RL_gid (Z_to_bv 64 (rnd_addr (la_rseq RL_la) sp argv envp))
                             (Z_to_bv 64 (xfn_base RL_top argv envp RL_execfn)))) /\
    bytes_at psegs m (rnd_addr (la_rseq RL_la) sp argv envp) (rnd_bytes draw).
  Proof.
    destruct ROK as (G & _).
    destruct (img_pieces psegs RL_la pph pentry sp RL_top argv envp RL_execfn uid RL_gid hw draw m IMG G)
      as (B0 & B1 & _ & B3 & B4 & _).
    rewrite (Startup_B.pauxv_auxv_words RL_la pentry sp RL_top argv envp RL_execfn uid RL_gid hw) in B3.
    exact (conj B0 (conj B1 (conj B3 B4))).
  Qed.

  (** the i-th argument as a C string, with the readable slack strlen needs (the image ends 8-aligned) *)
  Lemma argv_cstring : forall i s, nth_error argv i = Some s -> usp mod 8 = 0 ->
    exists p slack, nth_error (argv_ptrs RL_top argv envp RL_execfn) i = Some (Z_to_bv 64 p) /\ str_base RL_top argv envp RL_execfn <= p /\
      p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= usp + Z.of_nat (length (pimg sp argv envp uid hw draw)) /\
      bytes_at psegs m p (s ++ Z_to_bv 8 0 :: slack) /\
      (- (p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack).
  Proof.
    intros i s Hn _. destruct ROK as (G & _).
    exact (img_argv_cstring psegs RL_la pph pentry sp RL_top argv envp RL_execfn uid RL_gid hw draw m IMG G i s Hn).
  Qed.
End Pieces.

(* Where the strings and the block's end sit relative to [sp]. *)
Section Geom.
  Variables (sp : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw).
  Notation usp := (bv_unsigned sp).
  Hypothesis ROK : launch_ok RL_la sp RL_top argv envp RL_execfn.

  Lemma str_base_lo : usp + 8 * (argc argv + envc envp) + 184 <= str_base RL_top argv envp RL_execfn.
  Proof.
    destruct ROK as (G & _). pose proof (str_base_ge _ _ _ _ _ _ G) as SB.
    pose proof (head_len_ge (la_rseq RL_la) argv envp) as HL.
    assert (ASZ : (160 <= auxv_size (la_rseq RL_la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq RL_la); lia).
    lia.
  Qed.

  Lemma pimg_end : usp + Z.of_nat (length (pimg sp argv envp uid hw draw)) = bv_unsigned RL_top
                   /\ bv_unsigned RL_top <= 0x800000000000.
  Proof.
    destruct ROK as (G & TW). unfold sp_window_hi in TW.
    pose proof (img_length RL_la pph pentry sp RL_top argv envp RL_execfn uid RL_gid hw draw G) as L.
    unfold pimg. split; lia.
  Qed.
End Geom.

(* ================================================================== *)
(** ** §3 Facts at [main]'s entry, from [pat_main]'s clauses *)

(** an image chunk of the data segments at an address range the C runtime did not write
    (variant of Plain/Startup's [pimg_chunk] for [pat_main]'s clause) *)
End CANSEC1.
Ltac pimg_chunk0 NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells psegs m A cs);
  [ apply (InitMem.rw_cells_recast psegs m A [CB (length bs) bs] cs);
    [ apply (InitMem.rw_cells_image0 psegs m A bs);
      [ intros a Ha; cbn [length] in Ha; apply NONE; [lia| cbn [outside pcrt_written]; lia] | vm_compute; reflexivity | lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section CANSEC2. Context {rc : runConstT} {rl : runLaunchT}.
Section InitFacts.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (m : mem).
  Notation usp0 := (bv_unsigned sp0).
  Hypothesis NONE : forall a : word, (AddrU.seg2_lo <= bv_unsigned a < AddrU.img_hi)%Z -> outside (pcrt_written) (bv_unsigned a) -> m a = None.
  Hypothesis LIBC1 : rw_cells psegs m AddrU.d___libc [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
  Hypothesis LIBC2 : rw_cells psegs m (addr! (AddrU.d___libc + 0x8)) [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                                     C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
  Hypothesis GOTG : rw_cells psegs m AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)].
  Hypothesis GUARD : rw_cells psegs m AddrU.d___stack_chk_guard [C8 CAN].
  Hypothesis MI : mem_inv psegs m.
  Hypothesis IMG : bytes_at psegs m usp0 (pimg sp0 argv envp uid hw draw).
  Hypothesis SPLO : sp_window_lo <= usp0.
  Hypothesis HSEC : SECRET = InitMem.draw_secret draw.   (* the run constants are THIS entry's (RunConst.run_consts_of) *)
  Hypothesis HATOP : ATOP = usp0 - 8388608.
  Hypothesis ROK : launch_ok RL_la sp0 RL_top argv envp RL_execfn.

  Lemma heap_init : RHEAP (ps_init (reservedZ psegs) ATOP) [] m /\ rw_cells psegs m RAUXV_CELL [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp))].
  Proof.
    apply RMalloc_ifaceP.RHEAP_init_proof; [| exact LIBC1| exact LIBC2| exact GOTG| exact GUARD| exact MI].
    intros a Ha. apply NONE; [lia|]. unfold pcrt_written. cbn. lia.
  Qed.

  (** the aux vector facts get_random_secret needs, bounded at [usp0] *)
  Lemma rauxv_ok_init : rauxv_ok m usp0.
  Proof.
    destruct (stack_pieces sp0 argv envp uid hw draw m IMG ROK) as (_ & _ & AUXW & RND).
    destruct (pimg_end sp0 argv envp uid hw draw ROK) as [PE TW].
    pose proof (str_base_lo sp0 argv envp ROK) as SBL.
    destruct ROK as (G & _). pose proof (str_base_ge _ _ _ _ _ _ G) as SB.
    pose proof (head_len_eq (la_rseq RL_la) argv envp) as HL. pose proof (lsb_eq argv envp RL_execfn) as LE.
    pose proof (total_arg_bytes_nonneg argv). pose proof (total_arg_bytes_nonneg envp).
    pose proof (bv_unsigned_in_range 64 sp0) as RS0. unfold bv_modulus in RS0. cbn in RS0.
    atop_facts.
    set (VS := map bv_unsigned
                 [la_sysinfo_ehdr RL_la; cw_l1i_size (la_cache RL_la); cw_l1i_geom (la_cache RL_la);
                  cw_l1d_size (la_cache RL_la); cw_l1d_geom (la_cache RL_la); cw_l2_size (la_cache RL_la);
                  cw_l2_geom (la_cache RL_la); cw_l3_size (la_cache RL_la); cw_l3_geom (la_cache RL_la);
                  la_minsigstksz RL_la; hw; Z_to_bv 64 4096; Z_to_bv 64 100; Z_to_bv 64 0x10040;
                  Z_to_bv 64 56; Z_to_bv 64 10; Z_to_bv 64 0; Z_to_bv 64 0; pentry; uid; uid; RL_gid; RL_gid;
                  Z_to_bv 64 0; Z_to_bv 64 (xfn_base RL_top argv envp RL_execfn)]).
    assert (LR : Z.of_nat (length (rauxv_list VS (la_rseq RL_la) (rnd_addr (la_rseq RL_la) sp0 argv envp)))
                 = 2 * Z.of_nat (auxv_count (la_rseq RL_la))).
    { unfold rauxv_list, auxv_count. rewrite length_map. destruct (la_rseq RL_la); reflexivity. }
    exists (auxv_addr sp0 argv envp), VS, (la_rseq RL_la), (rnd_addr (la_rseq RL_la) sp0 argv envp).
    split; [apply (proj2 heap_init)|].
    split.
    { replace (rauxv_list VS (la_rseq RL_la) (rnd_addr (la_rseq RL_la) sp0 argv envp))
        with (Startup_B.pauxv RL_la hw pentry uid RL_gid (Z_to_bv 64 (rnd_addr (la_rseq RL_la) sp0 argv envp))
                              (Z_to_bv 64 (xfn_base RL_top argv envp RL_execfn))); [exact AUXW|].
      subst VS. unfold rauxv_list, Startup_B.pauxv, wz.
      destruct (la_rseq RL_la); cbn [map nth app]; rewrite !Z_to_bv_bv_unsigned; reflexivity. }
    split.
    { rewrite rnd_bytes_split in RND. apply bytes_at_app in RND. destruct RND as [_ R]. rewrite length_le8 in R.
      rewrite HSEC. unfold wz. exact R. }
    rewrite LR. unfold auxv_addr, rnd_addr, str_base, argc, envc in *.
    repeat split; lia.
  Qed.

  (** cli.c's [read_stage]: 64 KiB of .bss, still zero *)
  (* [comment removed for export]

 *)
  Definition byte_zero (s : PrimString.string) (off : N) : bool :=
    match hex_byte_at s off with Some b => Z.eqb (bv_unsigned b) 0 | None => false end.
  Fixpoint zscanN (s : PrimString.string) (fuel : nat) (base n : N) : bool :=
    match fuel with
    | O => N.eqb n 0
    | S f => if N.eqb n 0 then true else if N.eqb n 1 then byte_zero s base
             else let h := N.div2 n in (zscanN s f base h && zscanN s f (base + h) (n - h))%bool
    end.
  Lemma zscanN_sound : forall s fuel base n,
    zscanN s fuel base n = true -> forall i, (i < n)%N -> hex_byte_at s (base + i)%N = Some (Z_to_bv 8 0).
  Proof.
    clear. intros s fuel. induction fuel as [|f IH]; intros base n H i Hi; cbn [zscanN] in H.
    - apply N.eqb_eq in H. lia.
    - destruct (N.eqb_spec n 0) as [E0|Hn0]; [lia|].
      destruct (N.eqb_spec n 1) as [E1|Hn1].
      + subst n. replace i with 0%N by lia. rewrite N.add_0_r. unfold byte_zero in H.
        destruct (hex_byte_at s base) as [b|]; [|discriminate]. apply Z.eqb_eq in H. f_equal. apply bv_eq. rewrite H. reflexivity.
      + apply andb_prop in H as [H1 H2]. rewrite N.div2_div in *. set (h := (n / 2)%N) in *.
        destruct (N.lt_ge_cases i h) as [Hl|Hge]; [exact (IH _ _ H1 i Hl)|].
        specialize (IH _ _ H2 (i - h)%N ltac:(lia)). replace (base + h + (i - h))%N with (base + i)%N in IH by lia. exact IH.
  Qed.
  Lemma stage_scanN : zscanN Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003 64 (Z.to_N (PREAD_STAGE - AddrU.seg3_lo)) 65536 = true.
  Proof. vm_cast_no_check (@eq_refl bool true). Qed.
  Lemma stage_chunk_bytes : Z.to_N (Uint63.to_Z (PrimString.length Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003) / 2) = 0x3b000%N.
  Proof. vm_compute. reflexivity. Qed.
  Lemma stage_rw_bytes : forall n A, PREAD_STAGE <= A -> A + Z.of_nat n <= PREAD_STAGE + 65536 ->
    InitMem.rw_bytes_b psegs A (repeat (Z_to_bv 8 0) n) = true.
  Proof.
    clear. induction n as [|n IH]; intros A HA HB; [reflexivity|].
    cbn [repeat InitMem.rw_bytes_b]. unfold PREAD_STAGE in HA, HB.
    assert (SB : segment_byte_at (seg_bytes Tgt_checksum_fuzzer_dsl_ubsan_segment_003) (Z.to_N (A - AddrU.seg3_lo)) = Some (Z_to_bv 8 0)).
    { cbn [seg_bytes Tgt_checksum_fuzzer_dsl_ubsan_segment_003 segment_byte_at]. rewrite stage_chunk_bytes.
      replace (Z.to_N (A - AddrU.seg3_lo) <? 0x3b000)%N with true by (symmetry; apply N.ltb_lt; lia).
      replace (Z.to_N (A - AddrU.seg3_lo)) with (Z.to_N (PREAD_STAGE - AddrU.seg3_lo) + Z.to_N (A - PREAD_STAGE))%N by (unfold PREAD_STAGE; lia).
      apply (zscanN_sound _ 64 _ 65536%N stage_scanN). unfold PREAD_STAGE. lia. }
    assert (FS : find_segment psegs (bv_unsigned (wa A)) 1 = Some Tgt_checksum_fuzzer_dsl_ubsan_segment_003).
    { rewrite wa_unsigned by lia. rewrite p_find_segment_1 by lia.
      destruct (Z.leb_spec0 AddrU.img_lo A); destruct (Z.leb_spec0 (A + 1) AddrU.seg1_lo); cbn [andb]; try lia.
      destruct (Z.leb_spec0 AddrU.seg1_lo A); destruct (Z.leb_spec0 (A + 1) AddrU.seg2_lo); cbn [andb]; try lia.
      destruct (Z.leb_spec0 AddrU.seg2_lo A); destruct (Z.leb_spec0 (A + 1) AddrU.seg3_lo); cbn [andb]; try lia.
      destruct (Z.leb_spec0 AddrU.seg3_lo A); destruct (Z.leb_spec0 (A + 1) AddrU.img_hi); cbn [andb]; try lia. reflexivity. }
    unfold seg_rom, memory_read, wview. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable Tgt_checksum_fuzzer_dsl_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (seg_writable Tgt_checksum_fuzzer_dsl_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_ubsan_segment_003)) with AddrU.seg3_lo by (vm_compute; reflexivity).
    rewrite wa_unsigned by lia. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite SB.
    rewrite IH by (unfold PREAD_STAGE; lia). reflexivity.
  Qed.
  Lemma stage_init : STG m.
  Proof.
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "#$&1p%1p%2p%3p'2g0000g000JS1!s-$jS11g001MS12g001kS13Q!s%$g002PS14O1O1S15O1S16O1S17O1S18O1S19Q19g0035S1:g004@S1;p,1mg005MS1<g006`S1=g007@S1>g008JS1?g009TS1@f0O2g00:cS1AQ1>O1O3O4i202sjpB0120g00;CS1BQ18g00;bQ17g00<HS1CO2S1DQ1@O3S1Eg00<fQ1@g00=ES1Fg00=eS1GQ!uB'!s%C6O1!u]%H!s/%!s$3S1IO1S1Jg00>CS1Kg00>aS1LQ1IQ1Lg00??S1MQ1Lf0g00?YS1NQ1JO1S1OO3i211z!uG$1Q1KQ!s\'Q!sW$Q1If0O3!sE%g00@9S1P!s>%O2S1QQ1Og00@SS1RQ1Ig00A1S1Sp,2rcO1g00BDS1Tg00B_S1UQ!uiN!s%?g00C;S1VQ!s%93Q!sA<!s%5!yV&W!vw9O1S1X!sA;!s$Mg00C`S1Y!v6&O2Q1UQ!s5+!v5k!u^@!u<fO2O2S1ZQ1Ag00DkS1[O1Q10Q1[!uX$EWS1\Q1L!s3$F5S1]!s3+SS1^g00G7S1_!s;'GbS1`g00HAS1aQ1ag00HaS1bg00IAS1c!zw%IlS1d!z-$!|a$eg00JOS1fQ!s<&!zD$gO4g00K6S1hO7g00KVQ!t6&Q1bO2S1ig00L8f0f2Q1Pg00LjS1jg00MJS1kO2!{Q$!s6$jf0f2O2Q1kO3dg00NV!tJ%f!~Z$S1li224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!xV$C!tu$f0i257__arith!sD$5S1mi265ATOPR!s8$6O2O6Q1NQ1@!vB$O5S1nO6O3Q1Mg00PFS1oQ1@Q1JO3S1p!}e$oQ1J!s+$:Q!#55$!ye$V!y/4!y5/3!s/1!s+%!{p$O1S1qO1S1r!xf,S1s!x{5S1tQ1=Q1>Q1?f0Q1BQ18Q1Df0O3O2Q!#6//71npB0127!t~1MQ1of0!uB$!sE'P!sE%O2g00Pe!sx$!s~&!ui&uO2S1vg00QE!s>0wO6!sw%Q1v!s9&xQ1xg00QgS1y!x3$0!ta$p-0i282cspB1128S1z!#5?$!w6$RbS1{!sP-!sA$!s4%O1S1|g00SIp-0!s%%g00SgS1}O4S1~O4S20!wK,O2Q1yQ11Q12Q1HO1S21O1S22g00TEQ18O1pB1000S23!tk$z!s5'4Q1MQ23O1S25Q1{!sC%!tq'Q20O4S26!t6%O1!t2$0g00TgS27O1Q23Q24!sq'8!u5&27!u5$29Q1{!sH%Q25Q26O4S2:Q1:g00UfS2;!sR'Q28!si'<!tQ$!s=+Q29Q2:O4S2=g00VSS2>Q2<Q!s4$WIS2?!sR0:Q2?!t>'6Q2?!uB&20!s2$!w'-~g00X@!s1$}g00Y!yN$!s$&3Q1:O4Q1;g00YbS2@!t1+1;O2O8!{X$2@Q23!w=%O8Q1tQ2@!t;$tO2!zc+!z5$uO2S2A!z],!sD-v!sD&B!sD-2;!sD$!ty%!s-'i291l!yT$9S2Ci2:1a!s4$:S2D!vM$>Q2C!wA$!s[${!sf3Q1|Q1|O4S2EO4S2FQ2>Q2DQ2F!v5$!sc$2E!vA-!s^-g00ZNS2G!zS,!vB'=!sI%2AQ2B!u,$oQ19Q1>i2;2b!{R%;S2H!s/$7S2I!tf$oQ2H!|E%!tw&9!ue$MQ19O1!u8'O4S2JO4S2K!tw$IQ2K!tk$!sc$2J!s2$!s^+!tR$G!s^&!th%!w?%vg00[=!~V+!||$[h!tH&vQ1Jf0O6Q1uQ1u!x'$9!wT$O:!wS'!s-+!xo%!s9/O2O:O;i2<5lemmapB012<f0g00\W!#5i't!t#$2Q1TQ1UQ1tg00]lS2LQ21f0O2S2MO2g00^VS2NQ2Mg00_2S2O!s_$NQ1v!#;D$!sJ$_OS2P!#3q&o!sx+Q!ss%2O2S2QO2S2RQ2NQ2QQ!sl'f0O1O2S2SO2O2!#5H$f0!v;$wO6!sm3!sP$TO2!sj$T!sj'OO2S2UO2O2Q2!#Bd$O!s+$!sb13O2S2V!sb&V!sb%!u[%W!tI+1f0Q1IQ1R!s+$!#C7&Q1ZQ1n!#D$&!#9}$Q1IO3S2Xg00_kS2Y!t<34O2S2ZO2S2[!t?$ZQ2UO2S2\O!w4$!s<,O!w=%`RS2]!#;[&S2^!vv%S2_g00`o!sV$\!s\2Q1Lf0i2=1x!u2$=Q1LQ!sj$f0!uE&=S2`Q1IO1S2aO1S2bO2S2c!wu$aX!st$[Q1Pp-0Q2[O2Q1M!s1%Q2[O3eO3g00b>S2!#?9$LQ2N!t@$!t;&!s4$!#?t$bcQ2Nf!yH$O1i2>1y!sJ$>!sP'ZQ2ZQ!#GF$2ZO2Q2UQ2cg00cA!t$&!s%/2O!t4/!s19!sJ$!s%$P!tP%cg!t[+dJQ2O!t[&4O2i2?1m!s]$?!#<=&t!s%$!y?%tO2Q1OQ2bg00dnS2e!zz$!t]+N!s%$!t]9o!sj'!{%&!s>'JQ2aQ2e!sA$!sr+F!sa0NQ2`g00eS!y}$IQ1QO<S2fO<OBO<O6f2O4Q2_Q2YQ1p!z522^O3S2gQ2d!t+'!#4W&N!#;U'1oQ1og00f@!sc+f1!sI$!tx$3!sZ%!vB$3g00f]!vM&3!w}01@!{R,P!tQ-O2!uZ'fO<S2hf7O4S2iQ2gg00g@S2j!s[&!#Cj$!s['S2kg00ge!{J,lg00hG!{t$N!s<'!u#&2^!|n$O!#4H'IQ1C!sD0CO3!|/%m!s5$LQ1mi2@2z3pB212@i2A2H!s2%Ai2B4cstr!s4$BS2ni2C2E0!s5$Ci2D3Ha!s3%Di2E7PSTAGE!#EO$E!#EU-TQ!#4j2!u<$oO2O2p,4NONEf3!#3;32XQ!v:$Q!v5'2kQ2lQ!u,,LQ1AQ!#JR1haQ1L!#5C$pQ!#JO+i?S2q!#I:+`Q1a!s%$bg00icS2r!sB7Q1^!s=9c!tJ$!~;%tO2S2sQ1fg00jG!s9$4O2S2tO4Q1hO7!skA2tg00jjS2ug00kQ!s9$sQ1gO3S2v!sh&O7S2wg00l4S2xQ1aO1Q!t~^!#P$Lr!#Hr4!#H|,2yO2Q1fQ!u_LQ2u!tRU!s%+W!t[?!ta'zO2!vR+O8Q1iQ1l!#Mn$!#Mb$!#MY$i2F4__x1!}c$F!t_$!#9w%f0O2Q2Nf0Q!zZ%S2{!sB&2yf1!sB%1Q!t5$2!#FO$pB112Ff0!#:Y%:O2S2|f7O!t?%5!|`%!|Z%!|R%!|I%!|1/!{^S!#JL'!s%%!{m6Q!{a,Q!{\9Q2wQ!ybAg00lVS2}!sd9!sY;m:S2~!sB7f3O6!y7Q!#P~'!#Pf1!#PH1S30!s,%1!xj/6!|0;!uGP!|^TV!#S,33!#S#3VQ15O1!s$CS32!|m3!vw:4O6!ug~!ugHV!up1!ug2q!uN13!s3/4!s3/5!uhJ5!uh~!uhD!xT2VQ33O1S36O1S3!#Rt$38O1S39!uP/:!uPJ6!uP~!uPG!uJ+7!u4,!u:';!u:J7!u:%g00m!tO8O5!}X$7!#7J@!#7B$i2G4__p!#7P$Gi2H4__p!#D\$Hi2I4__p!#BW$Ii2J4__p!s^%Ji2K4__p5!s4$K!#6/5!#7~%Tf!#7y%31!#NI%nBS3<!#8%$!sH%Q1UQ32f1O2f3O2Q!sC65!sC$4!sC9:!sC$5!sC9;!sC$6!sC-g00n_S3=!#L1$!#9]2!s+$G!s+$!#S~$I!s+$J!s+$Kf0Q2NQ2|!xD<1VQ36!xG3O!#:u$!s^4VQ!{%/!sJ;13Q38!ssE3Q!~H/O!#h{$!sG$!#7d$Q2|O2Q2|f7O7!#<#Lg00o;g010FQ2VO2eO3i2L2Ha!sD$L!s+'0!s+':g011\Q1JQ1t!#<b7YQ1pQ2gQ2hf3O4S3>!#ER>!#<`1!#hv%!#<e'!#;1@s!|X$s!#Ao'!{j9!#Rs%1tO2f0!v5M!s]$<!s]$e!#q50UQ2WQ2o!#T_&!u{7!uk~v!uk$v!ukF2o!tt$!ukQO!#Vy9!uK,n!s]5O2S3?O!vQ$2UQ2O!vW$IO2O2eO4!v>~!v>61e!y'MC!y'V!#jG-UQ2Sg013J!}]'!#tb$3@!s6$HO1S3AO2S3B!#\E&!y^6!sC+!y^Tg013gQ3@Q3A!#35$1CQ3@!~t&C!s<0B!#5W,000!sH'@O2S3CQ3=g014O!sq%f1O3pB0!sR$012LQ!sG$!sX'!so/12!{1gg0153!#<9+!u7$21O3!{FI3B!x-,i2M6__sat4!s6$Mi2N!s6%!xH%N!xNIOQ!{0%vQ1wO6O8O2i2O1H!sE$OQ1@f0O6i2P1!sW%P!#r<-<!#i',@Q1EO!#p}/eO4o").
Qed.

  (** any zero .bss range inside segment 003's FILE-backed bytes, by one hex scan (generalises the read_stage lemma above; DSL edition) *)
  Lemma zero_rw_bytes : forall (LO : Z) (N : N) n A,
    zscanN Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003 64 (Z.to_N (LO - AddrU.seg3_lo)) N = true ->
    AddrU.seg3_lo <= LO -> LO <= A -> A + Z.of_nat n <= LO + Z.of_N N -> (Z.to_N (LO + Z.of_N N - AddrU.seg3_lo) <= 0x3b000)%N ->
    InitMem.rw_bytes_b psegs A (repeat (Z_to_bv 8 0) n) = true.
  Proof.
    clear. intros LO N. induction n as [|n IH]; intros A SC HS HA HB HN; [reflexivity|].
    cbn [repeat InitMem.rw_bytes_b].
    assert (SB : segment_byte_at (seg_bytes Tgt_checksum_fuzzer_dsl_ubsan_segment_003) (Z.to_N (A - AddrU.seg3_lo)) = Some (Z_to_bv 8 0)).
    { cbn [seg_bytes Tgt_checksum_fuzzer_dsl_ubsan_segment_003 segment_byte_at]. rewrite stage_chunk_bytes.
      replace (Z.to_N (A - AddrU.seg3_lo) <? 0x3b000)%N with true by (symmetry; apply N.ltb_lt; lia).
      replace (Z.to_N (A - AddrU.seg3_lo)) with (Z.to_N (LO - AddrU.seg3_lo) + Z.to_N (A - LO))%N by lia.
      apply (zscanN_sound _ 64 _ N SC). lia. }
    assert (FS : find_segment psegs (bv_unsigned (wa A)) 1 = Some Tgt_checksum_fuzzer_dsl_ubsan_segment_003).
    { rewrite wa_unsigned by lia. rewrite p_find_segment_1 by lia.
      pose proof reserved_top_plain as _.
      destruct (find_segment psegs A 1) eqn:EF; rewrite p_find_segment_1 in EF by lia;
      repeat (lazymatch type of EF with context [if ?c then _ else _] => destruct c eqn:?; cbn in EF end);
      repeat match goal with H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H | H : (_ && _)%bool = false |- _ => apply Bool.andb_false_iff in H; destruct H end;
      repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H | H : (_ <=? _) = false |- _ => apply Z.leb_gt in H end; try lia; congruence. }
    unfold seg_rom, memory_read, wview. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable Tgt_checksum_fuzzer_dsl_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (seg_writable Tgt_checksum_fuzzer_dsl_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (Z.of_N (seg_base Tgt_checksum_fuzzer_dsl_ubsan_segment_003)) with AddrU.seg3_lo by (vm_compute; reflexivity).
    rewrite wa_unsigned by lia. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite SB.
    rewrite IH by first [exact SC | lia]. reflexivity.
  Qed.
  Lemma zero_rw_cells : forall (LO : Z) (N : N) n A,
    zscanN Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003 64 (Z.to_N (LO - AddrU.seg3_lo)) N = true ->
    AddrU.seg3_lo <= LO -> LO <= A -> A + Z.of_nat n <= LO + Z.of_N N -> (Z.to_N (LO + Z.of_N N - AddrU.seg3_lo) <= 0x3b000)%N ->
    (forall a : word, A <= bv_unsigned a < A + Z.of_nat n -> m a = None) -> (1 <= Z.of_nat n) ->
    rw_cells psegs m A [CB n (repeat (Z_to_bv 8 0) n)].
  Proof.
    ltac2:(KReplay.run1z (kr_t_RDriver_kit ()) [] "##w0p%1p%2p%3p'2g00>aS10g015VS11g00PFS12Q10g00??S13g00LjS14g0164g017Zg018WS15Q!s%~!s%~!s%%g0196S16O1O1S17O1S18O1!s$~!s$@g019US19g01:3S1:f3g00=eS1;g001kS1<Q!s%Cg00C;S1=!s4$!s+&g002PS1>!tOEO1S1?O2O1f2O4g00MJS1@O3g00B_S1AQ1?f4O2Q1Af5f2!s/$g00_2S1B!ty$?YS1Cf4O1O2Q1Bf6g01:PS1Df5O1O2O2g01:nS1EQ19Q1:Q1Bf7Q1Df6!sW%!tG$g001MS1FQ!ubF!uW$=!s/-!uX$S1G!uYCHO1S1IO2g000jS1JQ!t>9!su&KO1S1L!sb'MO1S1NO1S1Og00BDS1PQ1Af6g00]lS1QQ1Nf0O2S1R!t-$^VS1SQ1R!v-$Q1Cf7!v%%O2Q!|c$TEQ!tN&LO1S1TO1S1UO1S1Vp,1mf!y'$0l4S1WQ1UO1O3pB1000i201apB1120Q1AQ1;!t|$!t-+g00QES1XQ1Ug00;bQ1Tg00<HS1YO2S1Zf8O3Q13Q12g00PeS1[!sP&CS1\Q1UQ!sI%O2!sO,Q!sJ$Q!sE+9O3S1]O2S1^f9!y9$QgS1_!#39$0JS1`g007@S1aO1p-0i212cs!u$$1S1b!sz$0!uS$RbS1cQ1`Q!sP&!sA$!s4%O1S1dg00SIp-0!s%%g00SgS1eO4S1fO4S1gg0035S1hg004@S1ip,1mO2Q1_Q1OQ1V!vN%S1jQ10Q1b!s5'k!t5$jO1S1lQ1c!sC%!td'Q1gO4S1mQ1hQ1iO1!ss$`g00TgS1nO1Q1jQ1k!sq'o!u$'n!u$%p!sv$jQ1kQ1lQ1mO4S1qQ!to$UfS1r!sR'Q1o!si'sQ!uy&!s=%Q1pQ1qO4S1tg00VSS1uQ1sQ!s4$WIS1v!sR0qQ1v!t>'m!s2$!uB%gQ!sO&!vv'fg00X@!s1$eg00Y1O3O4!s$&3Q1hO4Q1ig00YbS1w!t1,iO2O8p,1mQ1wQ1j!v~%O8f9!s6$0f9!z-$6`S1xQ1ag008JS1yf:!yB,:O3S1zO2S1{g00:cS1|!xN%3Q!sZ$Q1y!yu'!sL$}!s-&~Q!sO-r!sO$!uE%!s-'i221l!yk$2S20!{v%S21!vl$aQ2!yb%!sV$c!sa3Q1dQ1dO4S22O4S23Q1uQ21Q23!vT$!sc$22!v`-!s^-g00ZNS24!ze,!va'x!sI&{Q1~!u$$2!sJ$UO1S25Q1ai232b!{l%3S26i241n!s4$4S27!ts$2Q26!}#%!u+%!s]$Q13Q25O1!uE'O4S28O4S29!u+$7Q29!tx$!sc$28Q1v!s^,!t_$24!s^&!tu%!wc$}g00[=!tq$!t=%g00[h!tG&}f:f0O6Q1z!s%$w!sv$zO2O:!wY'!s-,w!v9,!wt&2O:O;i255lemmapB0125f0g00\WQ!}W%f8Q1]!}W$PQ1Af9Q1RO2Q!#6$'9Q1CQ1}!#6%&g00_O!#425;O3O2!s>$!sl$;Q!#6}$2O2S2:!sv%2:Q1Bf;Q1Cf0!su'!t_$4f0f;Q1X!sq-6!sn&:!sn&1O2S2;!sn&;Q1Bf:Q1Cf;!sn'f5f2g00A1S2<p,2rcO1!sh%Q1;!#:U?!s%M=!s%:!sA>!s%/!#;P;S2=!sA;!s$Mg00C`S2>!ur&O2Q1AQ!s5+!u{~!u{&=Q!u<gO!yE$?g00_kS2@Q!#@,-?Q1Df>!#@,'S2AO1S2BQ1I!#A3&`RS2CQ1YQ2AO2S2D!ul$HO1S2EO2S2Fg00b>S2GQ11Q10!t'$D!s`$1;JS2HQ2BQ10Q!si$f0O2i261x!z^$6S2I!tT,0f0!s<%!t_'!ta,J!wO$dnS2K!t0$!t6%0!u;$!s]/Q2I!s@'3!#=<$cgS2L!sW%g01;jQ19!|3$4!t^%Q2L!sW%g00dJS2Mf0O4O2O3!~%$@9S2N!u2+!sR+Q2MQ1Y!sN$2g01<NS2OQ!sO<;!t>%O2O2i271p!t{$7f0O1Q!s]=g01=3S2P!sb,!s],i281zn0112800030010127!s'$!vt'QQ2AQ2J!t+'JO!#5W$0!s=%O3eO<Q1IQ2E!sH'!x7$RO<f7O4Q2Fg01=QS2Sf?O1!~J$YQ1Df?!#BU%g@S2T!sA/C!sA,eS2U!s:$!xD$BQ1DfA!x7-V!sL$hGS2WQ1PQ1S!un$V!tn,C!s7'S2XQ2V!#5S$P!}'$VQ1Y!sO,XQ1YO3O2O2!s[&!t@%CQ1DfB!#H;+2!vq&!s%&|g00DkS2Y!#;3$2YO1g01>4S2Z!xs%haS2[Q10!#6_$\f1Q!s5%3O2S2]O4g00F5S2^!#C`&i?S2_g00G7S2`!s;'GbS2ag00HAS2bQ2bg00HaS2cg00icS2dQ!sQ&Q2aQ!sG$Q!sB$FSS2e!sB:IAS2f!tq%jGS2g!uD$>O2S2hg00JOS2iQ!s<&!#IL%2S2j!t~$K6S2kO7Q!t&9Q!s}$Q2jg00jjg00kQS2l!s9$h!sx'!#K=%2O3O4Q2kO7O7S2mQ1WQ2bO1Q2mO8g00KV!t-,cO2S2ng00L8f0f2!y}$4Q1@!x-&4g00Mjf!w+$Q1@O3dg00NV!t;$Yf1O3O4S2oi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!{k$<i2=4__x!|F%=i2>4__x3!s4$>!y#-PQ1Af0f!yF$Sf1Q1B!td%!yQ%!sD$1!tt%Sf2Q1Bf1f3!#<P&100!#Bn$<!s+$=!s+$>f0Q1CfCO1!#<P%9O2fBf7O4i2?7__arith!u#$?i2@2z3!s2$@i2A2H!s2%Ai2B5cstr0!s5$Bi2C4cstr!s4$Ci2D3HN!sA%Di2E5ATOPR!s5$EO2i2F2Ha!s4$F!ub$!s+%0g01>Rf;f:f9f8f7f6f5f4f3O9Q!#=m+2?Q!#8i1<Q1D!#>I$!}u&pO1S2q!#8i&!}d'pO2!#3H%rQ!#8T3Q2HQ2qQ!#87'<!#871;!#87/sO1Q!#82E2QQ2pQ2s!#4m&s!~v,pQ2s!#57/RO<f4O4S2tQ2rQ2Sf<!#5&-<!|8%uQ2T!s?/C!s?'vQ!#4~$!#;A$wQ!#4f/A!tE,DQ2A!#4[-A!#4[/D!#4['S2x!#4^/@!#6W'!#4^%S2y!z]-xQ2Yg01@?S2zg01@kS2{!#:i$ATS2|!sJ$7O2Q!s<$Q!s7&5Q1!#Vm$!s6&6O2O3S2}O3S2~g01B=S30O2Q1|Q2Y!#K?$!#5a$Q!#5\&EWS31!~%$f!s;&Q!s6'2Q2\O4O4Q!#5Z%Q2_!#3]8!#3t?!#3^$GO2S32Q2iQ2h!#3`%!#3[+!s}Ug00IlS3!w9$!ye$34Q2iQ32!t&4!tj?!sf&YO2S35!tj0O8O8Q2nQ2o!#4@$!#44$!#4'$!#3{$!#3s$!x''Af1f!w-$AQ1?!#\:%Q1Yf!#3C-!#3I1f0fBf?f<f=O4!#3'$!~}%!~w%!~n%!~f%!~_%!~V%g00>CQ12f9Q1!t3%!#J}$!#J,$g013J!#F$&!#[6$36!s6$MO1S37O2S38!#JP&!~n2!|B/!|3,2vQ2wQ2xQ!zj$g013gQ36Q37O!#LN$YQ36!ud'!s<08!up1!sH'6O2S39g00n_S3:g014O!sv%f1O3pB0!sW$012FQ39Q3:!s]'!st/12F!#Y3$!|K-!|Q,Q2z!|118O2S3;Q2}O3Q!{r%!sM0g01Bi!s-%CR!s]$P!#;I%Q3;O3Q2~!s^+!|R'!|T3!s+1]f5!|P'O4f2!s='[Q10f5O2!sD/O4f!si2!sL$4!sL1!sX1!}CBg01D3!{Y9!#?r:m:S3<!sB7f7O6!~;H!#er'!#ej&2S3=g01DWg01E>!sP$l!sV-LO2!#?V,K!#?V$S3>Q34O3S3?!#?a'!u':!~4B?!~i$5!~i'!uS:8O6!t1$!#44]Q3=!t9$!#8H$EO2!#50eQ!#Bp+jO3S3@!t0$>!#5-P@Q2ig015!tg$!tm%!}]%N!#C^+8!#5:J!#B#$i2G4__x4!s4$Gi2H4__x5!s4$Hi2I4__p!#Bm$Ii2J4__p!#3l$J!}a92WQ1Pf5!#;{$f4!#;h%2f3O2S3A!#7y%B!#<T,3BQ1YO2f6!#C4$Af5!w7$!sA$AQ1Bf4f5!sA&Q1Bf3f4O2!#433!#CN:!s+$G!s+$H!s+$I!s+$Jf!#Pk%f3Q1YO3!#51%!tz%DQ1DfC!#=d,f3!s8&fDQ1CfBO1fAf4f7f=O!vs%?i2K6__sat!#8>$Ki2L!s6%5!s6$L!#8NFQ1^!#[++9O3O6O8O2i2M1H!sG$Mi2N2Hn!wB$Ni2O5NONEq!s5$Oi2P2HN!s2$Pi2Q2HB!s2$Qi2R2HA!s2$Ri2S2HS!s2$Si2T2SC!s2$Ti2U1!sI%U!s+$4i2V1!sr%Vi2W2LO!s2$Wo").
Qed.
  Lemma aefext_scanN : zscanN Tgt_checksum_fuzzer_dsl_ubsan_seg_bytes_003 64 (Z.to_N (PAEF_EXT - AddrU.seg3_lo)) 4096 = true.
  Proof. vm_cast_no_check (@eq_refl bool true). Qed.

  (**            's statics, still as in the image: all zero (DSL edition) *)
  Lemma aef_cellsI_init : aef_cellsI m.
  Proof.
    unfold aef_cellsI, PAEF_BLOCK, PAEF_EXT.
    pimg_chunk0 NONE m AddrU.d_aef_armed%Z [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 z64; C4 z64] H1.
    pimg_chunk0 NONE m (AddrU.d_aef_armed + 16)%Z [C8 z64] H2.
    split; [exact H1|]. split; [exact H2|].
    apply (zero_rw_cells PAEF_EXT 4096%N); [exact aefext_scanN | unfold PAEF_EXT; lia | unfold PAEF_EXT; lia | unfold PAEF_EXT; cbn; lia | unfold PAEF_EXT; cbn; lia | | cbn; lia].
    intros a Ha. apply NONE; [unfold PAEF_EXT in Ha; cbn in Ha; lia| unfold pcrt_written; cbn; unfold PAEF_EXT in Ha; cbn in Ha; lia].
  Qed.

  (** dsl.c's statics block, still as in the image: all zero (DSL edition) *)
  Lemma dslc_cellsI_init : dslc_cellsI m.
  Proof.
    unfold dslc_cellsI, PDSL_STATICS, wz. exists (repeat (Z_to_bv 8 0) 3), (repeat (Z_to_bv 8 0) 3). split; [reflexivity|]. split; [reflexivity|].
    pimg_chunk0 NONE m AddrU.d_dsl_alloc_armed%Z [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3);
       C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 48 (repeat (Z_to_bv 8 0) 48)] H. exact H.
  Qed.

  (** the stdout pointer chain in the relro page (GOT slot of `stdout`, the `FILE *const stdout` cell), as in the image (DSL edition; su m0040) *)
  Lemma stdout_ptr_cells_init : stdout_ptr_cells m.
  Proof.
    unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST, wz.
    pimg_chunk0 NONE m AddrU.a_dsl_vnote_v_1%Z [C8 (Z_to_bv 64 AddrU.d_stdout)] H1.
    pimg_chunk0 NONE m AddrU.d_stdout%Z [C8 (Z_to_bv 64 RSTDOUT)] H2.
    exact (conj H1 H2).
  Qed.

  (** the relro page below the allocator's GOT slot is never written by the start-up: the image shows through (DSL edition) *)
  Lemma harness_cells_init : harness_cells m.
  Proof.
    intros a Ha. unfold PRELRO_LO, PRELRO_HI in Ha.
    apply NONE; [rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; unfold pcrt_written; cbn; lia].
  Qed.

  (** the statics the target_* calls read, still as in the image ([RDriver_iface.trun_cells0], DSL edition) *)
  Lemma trun_cells0_init : trun_cells0 m.
  Proof. exact (conj aef_cellsI_init (conj dslc_cellsI_init (conj stdout_ptr_cells_init harness_cells_init))). Qed.

  (** the stderr FILE exactly as in the image *)
  Lemma stderr_file0_init : stderr_file0 m.
  Proof.
    unfold stderr_file0, file_cells, wz.
    pimg_chunk0 NONE m AddrU.d___stderr_FILE%Z (file_cells (Z_to_bv 64 5) 0 0 0 AddrU.f___stdio_write AddrU.d_stdout__buf 0 2 (Z_to_bv 64 0) 0xffffffff (repeat (Z_to_bv 8 0) 80)) H.
    unfold file_cells in H. exact H.
  Qed.
End InitFacts.

(* ================================================================== *)
(** ** §4 Facts out of [RHEAP]: the libc head cells [exit] needs, the canary cells *)

(** four arbitrary bytes are some word's [le4] *)
Lemma le4_of_bytes : forall b0 b1 b2 b3 : byte, exists w : word, le4 w = [b0; b1; b2; b3].
Proof.
  intros b0 b1 b2 b3.
  pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  unfold bv_modulus in R0, R1, R2, R3. cbn in R0, R1, R2, R3.
  set (v := bv_unsigned b0 + 2^8 * bv_unsigned b1 + 2^16 * bv_unsigned b2 + 2^24 * bv_unsigned b3).
  exists (Z_to_bv 64 v). unfold le4. rewrite Z_to_bv_unsigned.
  assert (HV : 0 <= v < 2^32) by (subst v; lia).
  replace (bv_wrap 64 v) with v by (unfold bv_wrap, bv_modulus; rewrite Z.mod_small; [reflexivity|]; cbn; lia).
  cbn [Z_to_le_bytes]. rewrite !Z.shiftr_shiftr by lia. cbn [Z.add].
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (E0 : Z_to_bv 8 v = b0).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v. Z.div_mod_to_equations. nia. }
  assert (E1 : Z_to_bv 8 (v / 2^8) = b1).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v. Z.div_mod_to_equations. nia. }
  assert (E2 : Z_to_bv 8 (v / 2^16) = b2).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v. Z.div_mod_to_equations. nia. }
  assert (E3 : Z_to_bv 8 (v / 2^24) = b3).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v. Z.div_mod_to_equations. nia. }
  rewrite E0, E1, E2, E3. reflexivity.
Qed.

(** any byte of [       ,        ) reads and is writable, whatever the overlay *)
Lemma libc_head_byte : forall (m : mem) (a : Z), AddrU.d___libc <= a < (addr! (AddrU.d___libc + 0x8)) ->
  exists b : byte, mrd psegs m (wa a) = Some b /\ wview psegs m (wa a) <> None.
Proof.
  intros m a Ha.
  assert (IMG : exists b0, seg_rom psegs (wa a) = Some b0 /\ wview psegs (fun _ => None) (wa a) <> None).
  { assert (E : a = AddrU.d___libc \/ a = (addr! (AddrU.d___libc + 0x1)) \/ a = (addr! (AddrU.d___libc + 0x2)) \/ a = (addr! (AddrU.d___libc + 0x3)) \/ a = (addr! (AddrU.d___libc + 0x4)) \/ a = (addr! (AddrU.d___libc + 0x5)) \/ a = (addr! (AddrU.d___libc + 0x6)) \/ a = (addr! (AddrU.d___libc + 0x7))) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; (eexists; split; [vm_compute; reflexivity| vm_compute; discriminate]). }
  destruct IMG as (b0 & SR & WV).
  destruct (m (wa a)) as [b|] eqn:E.
  - exists b. split; [unfold mrd; rewrite E; reflexivity|]. unfold wview. rewrite E. discriminate.
  - exists b0. split; [unfold mrd; rewrite E; exact SR|]. unfold wview in *. rewrite E. exact WV.
Qed.

Lemma RHEAP_libc_head : forall s LB m, RHEAP s LB m ->
  exists (cdt thr sec : byte) (tm1 : word),
    rw_cells psegs m AddrU.d___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
Proof.
  intros s LB m (st & LB0 & _ & _ & MREP & _).
  destruct MREP as (_ & _ & (_ & NL & _) & _).
  destruct (libc_head_byte m AddrU.d___libc ltac:(lia)) as (b0 & R0 & W0).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x1)) ltac:(lia)) as (b1 & R1 & W1).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x2)) ltac:(lia)) as (b2 & R2 & W2).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x4)) ltac:(lia)) as (b4 & R4 & W4).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x5)) ltac:(lia)) as (b5 & R5 & W5).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x6)) ltac:(lia)) as (b6 & R6 & W6).
  destruct (libc_head_byte m (addr! (AddrU.d___libc + 0x7)) ltac:(lia)) as (b7 & R7 & W7).
  destruct (le4_of_bytes b4 b5 b6 b7) as [tm1 Htm].
  destruct NL as [[_ NLB] NLW]. unfold RNEED_LOCKS in NLB, NLW.
  pose proof (proj2 (proj2 NLB) 0%nat ltac:(cbn; lia)) as R3. cbn [cells_bytes cbytes app nth_error b8 MallocRep.b8] in R3.
  pose proof (proj2 (proj2 NLW) 0 ltac:(cbn; lia)) as W3.
  exists b0, b1, b2, tm1. split; [split|].
  - cbn. repeat split; exact I.
  - cbn [cells_bytes cbytes app]. rewrite Htm. cbn [app]. split; [lia|]. split; [cbn; lia|].
    intros i Hi. cbn [length] in Hi.
    destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ]; try lia.
    + exact R0. + exact R1. + exact R2.
    + replace (AddrU.d___libc + 3) with ((addr! (AddrU.d___libc + 0x3)) + Z.of_nat 0) by lia. exact R3.
    + exact R4. + exact R5. + exact R6. + exact R7.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|].
    intros i Hi.
    assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; cbn [Z.add].
    + exact W0. + exact W1. + exact W2.
    + replace (AddrU.d___libc + 3) with ((addr! (AddrU.d___libc + 0x3)) + 0) by lia. exact W3.
    + exact W4. + exact W5. + exact W6. + exact W7.
Qed.

(** the canary cells are part of the allocator's representation (guard value 0) *)
Lemma RHEAP_ssp : forall s LB m, RHEAP s LB m -> ssp_cells m CAN.
Proof.
  intros s LB m (st & LB0 & _ & _ & MREP & _). destruct MREP as (_ & _ & (_ & _ & _ & G1 & G2) & _).
  unfold ssp_cells, got_ssp, ssp_guard. unfold RGOT_SSP, RSSP_GUARD in G1, G2. split; [exact G1| exact G2].
Qed.
End CANSEC2.
