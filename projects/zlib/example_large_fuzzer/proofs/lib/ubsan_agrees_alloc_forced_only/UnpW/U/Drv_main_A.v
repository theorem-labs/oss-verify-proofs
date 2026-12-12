(* reloc-zl14c *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import Tac Image. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import SysStep. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import ZInst. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import ZTarget. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Target. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Driver. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.P Require Import Str_tac Startup_glue. From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import InitMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Import Layout Exit Startup Printf_lib Printf_stdio_iface Zlib_iface Driver_iface Drv_kit Drv_main_defs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import TgtO_example_large_fuzzer_ubsan.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Drv_main_A () := KReplay.lz_vm "#$Q8C:9OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only4UnpW1U:Drv_main_A<stack_piecesI47Corelib4Init5Logic3and00C9!tXq3Lib3Mem8bytes_at!uax3Lib5Image5usegsC45stdpp9bitvector;definitions;bv_unsignedK!v%+7Numbers7BinNums1N02!sD=8positive!sKI3!vv{3le8!udA7Z_to_bv!tPs1P7InitMem4argcC56Stdlib6ZArith6BinInt1Z3ad!w+?Z02!v:xArr4u64sC!{R19Datatypes3appI!vX@2bv!{wu!vU,9argv_ptrsC4ELinuxProcessSemantics?!s<2;StackLayout6ed_top!tmu3Rnd8run_draw!t,y:run_execfnK!we;4list!|k?1Z01!sdB1!x'~envp_addr!t2~!t2$!y7$!zC~uxv!u>%!#9zx9Startup_B5pauxv!yhy6run_la!t'~hw!#58;4of_N!v]s5WorldOTgtO_!si7_!se$1M7init_pc!uqy7run_gid!z?}8rnd!z>%!#5[U7la_rseq!tm~xfn_base!t1~str!t1%!uxV?flatten_string!#30}8env!v$~tMem9rnd_bytes!#4;w7M!s>$U;R!s/%Tree8rauxv_ok!#HQ~!#HQ$:img_at_end!#HO72eq00I!#;6>0!#41;6of_nat!#@{;6length!u[z7!#82%6!uX%!tt<2le!w,~!w,&;!|]'_lo!#Ek<mul!#G7}envc!#J5F!#@/}7geom_ok!#3[J5State<sp_window_hi!tk}!wj,g!#6W~head_len!u?~!t1'_eq!#7eV:auxv_count!xy~gap!u}~Mem6lsb_!#<u~3lsb!v~K3Run?total_arg!#9F%!th|F!t82_nonneg!#TB@D!#W$,_in_range!#65=t!suA:bv_modulu!#RM,5Lists7ListDef3map!#?FWla_sysinfo_eh!#C+X;cw_l1i_siz!#@rW8la_cache!tK_geom!sf]d!u3\!sf'!tN[:cw_l2!tM\!se&!tL`3!tLa3!tL\>la_minsigstkszI!#UD@0C!#B468eq_ind_r!sd<3na!sc0!|G2nthK!sa@1!sEA2!u,=bool00K!sFA!t,3!#D[+1!s`B2!#BKw6!#Gc$9!s,%Rep2wzC4!#4i%!vZ%4List:!#EI$_map!#ID~!#ID/:!#ID$list!vT:x01!#HK9x!#isx4Step8rw_cell!#LF~cU:R!wZ+:RAUXV_CELLI!uKv5Cells4cell00K!t/~ell!#GKv3Rnd9rr_secret!xew7Ceiling=!sD%c!s4%!#KV<pow!zp83and01!#5075proj2!yh~cU=!yh&_iface5RHEAP!t?x4Spec4Prog7ps_init!t5~Prog9reservedZ!#5{~<!s,%Blocks5blockC<!t=v!#x90With!z=&19InitFacts9heap!vy%!{Vv6MStateC!#ss%_!#F_,!z{86!#=,$!#NX}draw_canary!t4~!t4$!#3Mx!t4,?!#^V'_splitI!#B&I<MemImageType7Segment!#\R-!#[l2option!#~D|<!#~D&_app!t3{!#?_&!#{`C:bv_extract!#EtV9ed_random!#7}<sub!sC34Znat5Nat2Z9i!#P='!sh;>pow_po!sN'!#@J74True!#aS=:pow!sf+!sJ&9micromega:ZM!s1';!s_%!wR$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKi!#ea3!#Gj,uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op2!wg8!sp24!sIE!#K%=!v=$!sF=!#3R&2!wF<8B!ul&C!zS@CZ!sT$Checker_sound!sXA=!sX0C!z'<4findK!sq@!{x03!w@D5Psatz!wi8!s{;2!s{K6!s{N!y]F!y6F5!tiK!y_?3P!#Qz0!#o=53!{8I!uKF7!u$K!uQL!sx7!~>35!sJF!uZJ5!#?'~!#Q:%_recast!#Nu~ell05K!$5sC1!#dTA!#D{&obligation_1!#sGy6!#]G%file!#TY}!#Y335zeros!xd~!xd+image!#;T6;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkrel!#`M8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!~TF!#3DF!#\~85False!#HXx5Frame7outside!#~R~tup;crt_writt!#t/~:rw!#M7%b!x&B;!{H&_revK!#Gt<1C!#5u{8!}F%wf!t1};!t1%!#uQw!t4,:!t4%size".
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Notation pph := TgtO_example_large_fuzzer_ubsan.M.phdrs.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].

(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
(* port727 (a worker): the auxv as P/Startup_B states it (pauxv), named qualified; the image's entry word *)
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.U Require Startup_B.
Notation pentry := (Z_to_bv 64 (Z.of_N TgtO_example_large_fuzzer_ubsan.M.init_pc)).
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Malloc Require Import CeilWin.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Lib Require Import StoreFast.  (* [comment removed for export] *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
(* [comment removed for export] *)
Local Definition zidle (P : Prop) : Prop := P.
Local Ltac zidle1 H := let T := type of H in change (zidle T) in H.
Local Ltac zidle_nsp H A sp := lazymatch A with context [bv_unsigned sp] => fail | _ => zidle1 H end.
Local Ltac zidle_begin sp n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(bv_unsigned sp - n, bv_unsigned sp)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : ro_cells segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u32arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u64arr segs m ?A _ |- _ => zidle_nsp H A sp
    | H : bytes_at segs m ?A _ |- _ => zidle_nsp H A sp
    | H : u8ro segs m ?A _ |- _ => zidle_nsp H A sp
    end
  end.
Local Ltac zidle_end MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch type of MUz with munch _ ?m _ =>
      try unfold zidle in *; transport_after_call segs m mm MUz WMz; clear MUz WMz end end.
(* [comment removed for export] *)
Local Ltac zidle_end_m m :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    lazymatch goal with MU : munch _ m mm, WM : wmono _ m mm |- _ =>
      unfold zidle in *; transport_after_call usegs m mm MU WM end end.
(* [comment removed for export] *)
Local Ltac zidle_nspZ H A q := lazymatch A with context [q] => fail | _ => zidle1 H end.
Local Ltac zidle_beginZ q n MUz WMz :=
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl [(q - n, q)]%Z m) as MUz; pose proof (wmono_refl segs m) as WMz;
    repeat match goal with
    | H : rw_cells segs m ?A _ |- _ => zidle_nspZ H A q
    | H : ro_cells segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u8arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u32arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u64arr segs m ?A _ |- _ => zidle_nspZ H A q
    | H : bytes_at segs m ?A _ |- _ => zidle_nspZ H A q
    | H : u8ro segs m ?A _ |- _ => zidle_nspZ H A q
    end
  end.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
(* [comment removed for export] *)
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof ceil_window_holds as CEIL_RANGE__); unfold ceil_window in *; std_nia__].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.flia ::= first [ assumption | OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.slim; lia | lia ].
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.ZBridge.mlia ::= Z.div_mod_to_equations; lia.
Local Ltac OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib.Step.slia ::= first [ exact I | lia | split; [lia|exact I] ].
Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Lemma Z_to_bv8_unsigned : forall b : byte, Z_to_bv 8 (bv_unsigned b) = b.
Proof. intros b. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.
Lemma zbytes_map_unsigned' : forall bs : list byte, map (Z_to_bv 8) (map bv_unsigned bs) = bs.
Proof. induction bs as [|b bs IH]; [reflexivity|]. cbn [map]. rewrite IH, Z_to_bv8_unsigned. reflexivity. Qed.
Lemma zb_map_unsigned : forall bs : list byte, zb (map bv_unsigned bs) = bs.
Proof. intros bs. unfold zb. induction bs as [|b bs IH]; [reflexivity|]. cbn [map]. rewrite IH, Z_to_bv8_unsigned. reflexivity. Qed.
Lemma map_unsigned_pos : forall bs : list byte, ~ In (Z_to_bv 8 0) bs -> Forall (fun c => 0 < c < 256) (map bv_unsigned bs).
Proof.
  intros bs NI. apply Forall_forall. intros c Hc. apply in_map_iff in Hc. destruct Hc as (b & <- & Hb).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R.
  destruct (Z.eq_dec (bv_unsigned b) 0) as [E|NE]; [|lia].
  exfalso. apply NI. replace (Z_to_bv 8 0) with b; [exact Hb|]. apply bv_eq. rewrite E. reflexivity.
Qed.
Lemma ceil8_le : forall e E, E mod 8 = 0 -> e <= E -> e + (- e) mod 8 <= E.
Proof. intros e E H1 H2. Z.div_mod_to_equations. lia. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section Pieces.
  (* port727 (a worker; ruling (ii)): the block is the family's img_at ('s build_stack_bytes) and the launch's
     geometry comes as GEOM; the pieces are read off by P/InitMem's img_pieces (the donor's Plain/RDriver_kit form). *)
  Variables (sp : word) (argv envp : list (list byte)) (uid : word) (m : mem).
  Notation usp := (bv_unsigned sp).
  Hypothesis IMG : bytes_at usegs m usp (img_at sp argv envp uid).
  Hypothesis GEOM : launch_ok run_la sp (ed_top run_draw) argv envp run_execfn.

  (* the old seven conjuncts in the old order, over P/InitMem's forms (the envp pointers and the two string
     blocks are read by no caller of the walk; they still hold, so they are kept) *)
  Lemma stack_pieces :
    bytes_at usegs m usp (le8 (Z_to_bv 64 (argc argv))) /\
    bytes_at usegs m (usp + 8) (u64s (argv_ptrs (ed_top run_draw) argv envp run_execfn ++ [Z_to_bv 64 0])) /\
    bytes_at usegs m (envp_addr sp argv) (u64s (envp_ptrs (ed_top run_draw) argv envp run_execfn ++ [Z_to_bv 64 0])) /\
    bytes_at usegs m (auxv_addr sp argv envp)
      (u64s (Startup_B.pauxv run_la run_hw pentry uid run_gid (Z_to_bv 64 (rnd_addr (la_rseq run_la) sp argv envp))
                             (Z_to_bv 64 (xfn_base (ed_top run_draw) argv envp run_execfn)))) /\
    bytes_at usegs m (str_base (ed_top run_draw) argv envp run_execfn) (flatten_strings argv) /\
    bytes_at usegs m (env_base (ed_top run_draw) argv envp run_execfn) (flatten_strings envp) /\
    bytes_at usegs m (rnd_addr (la_rseq run_la) sp argv envp) (rnd_bytes run_draw).
  Proof.
    destruct GEOM as (G & _).
    destruct (img_pieces usegs run_la pph pentry sp (ed_top run_draw) argv envp run_execfn uid run_gid run_hw run_draw m IMG G)
      as (B0 & B1 & B2 & B3 & B4 & B5 & B6 & _).
    rewrite (Startup_B.pauxv_auxv_words run_la pentry sp (ed_top run_draw) argv envp run_execfn uid run_gid run_hw) in B3.
    rewrite app_assoc in B2. apply bytes_at_app in B2. destruct B2 as [B2 _].
    repeat match goal with |- _ /\ _ => split end.
    - exact B0.
    - exact B1.
    - rewrite u64s_app. cbn [u64s]. rewrite app_nil_r. exact B2.
    - exact B3.
    - exact B5.
    - exact B6.
    - exact B4.
  Qed.

  (* [comment removed for export] *)
  Lemma argv_cstring : forall i s, nth_error argv i = Some s -> usp mod 8 = 0 ->
    exists p slack, nth_error (argv_ptrs (ed_top run_draw) argv envp run_execfn) i = Some (Z_to_bv 64 p) /\
      str_base (ed_top run_draw) argv envp run_execfn <= p /\
      p + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= usp + Z.of_nat (length (img_at sp argv envp uid)) /\
      bytes_at usegs m p (s ++ Z_to_bv 8 0 :: slack) /\
      (- (p + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack).
  Proof.
    intros i s Hn _. destruct GEOM as (G & _).
    exact (img_argv_cstring usegs run_la pph pentry sp (ed_top run_draw) argv envp run_execfn uid run_gid run_hw run_draw m IMG G i s Hn).
  Qed.
End Pieces.

(* port727 (a worker): where the strings and the block's end sit relative to [sp] (the donor's Section Geom). *)
Section Geom.
  Variables (sp : word) (argv envp : list (list byte)) (uid : word).
  Notation usp := (bv_unsigned sp).
  Hypothesis GEOM : launch_ok run_la sp (ed_top run_draw) argv envp run_execfn.

  Lemma str_base_lo : usp + 8 * (argc argv + envc envp) + 184 <= str_base (ed_top run_draw) argv envp run_execfn.
  Proof.
    destruct GEOM as (G & _). pose proof (str_base_ge _ _ _ _ _ _ G) as SB.
    pose proof (head_len_ge (la_rseq run_la) argv envp) as HL.
    assert (ASZ : (160 <= auxv_size (la_rseq run_la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq run_la); lia).
    lia.
  Qed.

  Lemma img_at_end : usp + Z.of_nat (length (img_at sp argv envp uid)) = bv_unsigned (ed_top run_draw)
                     /\ bv_unsigned (ed_top run_draw) <= 0x800000000000.
  Proof.
    destruct GEOM as (G & TW). unfold sp_window_hi in TW.
    pose proof (img_length run_la pph pentry sp (ed_top run_draw) argv envp run_execfn uid run_gid run_hw run_draw G) as L.
    unfold img_at. split; lia.
  Qed.
End Geom.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
End WithCeiling0.
Ltac img_chunk0 NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells usegs m A cs);
  [ apply (InitMem.rw_cells_recast usegs m A [CB (length bs) bs] cs);
    [ apply (InitMem.rw_cells_image0 usegs m A bs);
      [ intros a Ha; cbn [length] in Ha; apply NONE; [lia| cbn [outside crt_written]; lia] | vm_compute; reflexivity | lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

(* [comment removed for export] *)
From Stdlib Require PrimString PrimInt63 Uint63.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Module PERF_HEX__.
Import PrimInt63 Uint63.
Definition is_hexc__ (c : PrimInt63.int) : bool :=
  ((Uint63.leb 48%uint63 c && Uint63.leb c 57%uint63) || (Uint63.leb 97%uint63 c && Uint63.leb c 102%uint63))%bool.
Fixpoint hex_all_z__ (s : PrimString.string) (z : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => is_hexc__ (PrimString.get s (Uint63.of_Z z)) && hex_all_z__ s (z + 1) n'
  end.
Lemma hex_all_z_spec__ : forall s n z, hex_all_z__ s z n = true ->
  forall k, (z <= k < z + Z.of_nat n)%Z -> is_hexc__ (PrimString.get s (Uint63.of_Z k)) = true.
Proof.
  intros s n. induction n as [|n IH]; intros z H k Hk; [lia|].
  cbn [hex_all_z__] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec k z) as [->|NE]; [exact H1|]. apply (IH (z + 1)%Z H2). lia.
Qed.
Lemma is_hexc_nybble__ : forall c, is_hexc__ c = true -> (hex_nybble c <? 16)%N = true.
Proof.
  intros c H. unfold is_hexc__ in H. unfold hex_nybble.
  pose proof (Uint63.to_Z_bounded c) as B.
  destruct (Uint63.leb 48%uint63 c) eqn:E1; destruct (Uint63.leb c 57%uint63) eqn:E2; cbn [andb orb] in H |- *.
  - apply Uint63.leb_spec in E1, E2. change (Uint63.to_Z 48%uint63) with 48%Z in E1. change (Uint63.to_Z 57%uint63) with 57%Z in E2.
    apply N.ltb_lt. lia.
  - apply andb_prop in H. destruct H as [H3 H4]. rewrite H3, H4. cbn [andb].
    apply Uint63.leb_spec in H3, H4. change (Uint63.to_Z 97%uint63) with 97%Z in H3. change (Uint63.to_Z 102%uint63) with 102%Z in H4.
    apply N.ltb_lt. lia.
  - apply andb_prop in H. destruct H as [H3 H4]. rewrite H3, H4. cbn [andb].
    apply Uint63.leb_spec in H3, H4. change (Uint63.to_Z 97%uint63) with 97%Z in H3. change (Uint63.to_Z 102%uint63) with 102%Z in H4.
    apply N.ltb_lt. lia.
  - apply andb_prop in H. destruct H as [H3 H4]. rewrite H3, H4. cbn [andb].
    apply Uint63.leb_spec in H3, H4. change (Uint63.to_Z 97%uint63) with 97%Z in H3. change (Uint63.to_Z 102%uint63) with 102%Z in H4.
    apply N.ltb_lt. lia.
Qed.
Lemma hex_byte_at_some__ : forall s (i : N),
  (2 * Z.of_N i + 1 < Uint63.to_Z (PrimString.length s))%Z ->
  is_hexc__ (PrimString.get s (Uint63.of_Z (2 * Z.of_N i))) = true ->
  is_hexc__ (PrimString.get s (Uint63.of_Z (2 * Z.of_N i + 1))) = true ->
  exists b, hex_byte_at s i = Some b.
Proof.
  intros s i HL H0 H1. unfold hex_byte_at.
  pose proof (Uint63.to_Z_bounded (PrimString.length s)) as B.
  rewrite N2Z.inj_add, N2Z.inj_mul. change (Z.of_N 2) with 2%Z. change (Z.of_N 1) with 1%Z.
  assert (LT : Uint63.ltb (Uint63.of_Z (2 * Z.of_N i + 1)) (PrimString.length s) = true).
  { apply Uint63.ltb_spec. rewrite Uint63.of_Z_spec. rewrite Z.mod_small; [lia|]. unfold Uint63.wB in *. lia. }
  rewrite LT. cbn [orb].
  rewrite (is_hexc_nybble__ _ H0), (is_hexc_nybble__ _ H1). cbn [andb]. eexists. reflexivity.
Qed.
Lemma stk_of_seg__ : forall segs (m : word -> option byte) (seg : Segment) (c : PrimString.string) (lo hi : Z),
  (0 <= lo)%Z -> (hi <= 2^64)%Z ->
  (forall a : Z, (lo <= a < hi)%Z -> find_segment segs a 1 = Some seg) ->
  seg_readable seg = true -> seg_writable seg = true -> seg_bytes seg = [c] ->
  (Z.of_N (seg_base seg) <= lo)%Z ->
  (2 * (hi - Z.of_N (seg_base seg)) <= Uint63.to_Z (PrimString.length c))%Z ->
  hex_all_z__ c (2 * (lo - Z.of_N (seg_base seg))) (Z.to_nat (2 * (hi - lo))) = true ->
  (forall a : word, (lo <= bv_unsigned a < hi)%Z -> m a = None) ->
  stk segs m lo hi.
Proof.
  intros segs m seg c lo hi L0 H64 FS RD WR SB BL LEN HX NONE'.
  split; [exact L0|]. split; [exact H64|]. intros a Ha.
  assert (Ua : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
  assert (Hm : m (wa a) = None) by (apply NONE'; rewrite Ua; exact Ha).
  remember (Z.to_N (a - Z.of_N (seg_base seg))) as off eqn:Hoff.
  assert (Eoff : Z.of_N off = (a - Z.of_N (seg_base seg))%Z) by (rewrite Hoff; rewrite Z2N.id by lia; reflexivity).
  assert (KEY : exists b, segment_byte_at [c] off = Some b).
  { cbn [segment_byte_at].
    assert (LT : (off <? Z.to_N (Uint63.to_Z (PrimString.length c) / 2))%N = true).
    { apply N.ltb_lt. apply N2Z.inj_lt. rewrite Eoff, Z2N.id by (apply Z.div_pos; [apply Uint63.to_Z_bounded| lia]).
      cut (a - Z.of_N (seg_base seg) + 1 <= Uint63.to_Z (PrimString.length c) / 2)%Z; [lia|].
      apply Z.div_le_lower_bound; lia. }
    rewrite LT. apply hex_byte_at_some__.
    - rewrite Eoff. lia.
    - apply (hex_all_z_spec__ c _ _ HX). rewrite Eoff, Z2Nat.id by lia. lia.
    - apply (hex_all_z_spec__ c _ _ HX). rewrite Eoff, Z2Nat.id by lia. lia. }
  destruct KEY as [b KEY].
  split.
  - unfold wview. rewrite Hm, Ua, (FS a Ha), WR, SB. rewrite <- Hoff, KEY. discriminate.
  - exists b. unfold mrd. rewrite Hm. unfold seg_rom, memory_read. rewrite Ua, (FS a Ha), RD, SB. rewrite <- Hoff.
    change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite KEY. reflexivity.
Qed.
End PERF_HEX__.
Lemma find_seg3__ : forall a, (0x2d000 <= a < 0x5f000)%Z -> find_segment usegs a 1 = Some TgtO_example_large_fuzzer_ubsan_segment_003.
Proof.
  intros a Ha. unfold Image.usegs, TgtO_example_large_fuzzer_ubsan.M.loaded_segments, TgtO_example_large_fuzzer_ubsan_loaded_segments.
  cbn [find_segment seg_base seg_size TgtO_example_large_fuzzer_ubsan_segment_000 TgtO_example_large_fuzzer_ubsan_segment_001 TgtO_example_large_fuzzer_ubsan_segment_002 TgtO_example_large_fuzzer_ubsan_segment_003 Z.of_N].
  repeat match goal with |- context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E end;
  try reflexivity;
  repeat match goal with
  | H : (_ && _)%bool = true |- _ => apply andb_prop in H; destruct H
  | H : (_ && _)%bool = false |- _ => apply andb_false_iff in H; destruct H
  | H : (_ <=? _)%Z = true |- _ => apply Z.leb_le in H
  | H : (_ <=? _)%Z = false |- _ => apply Z.leb_gt in H
  end; lia.
Qed.

Section WithCeiling1. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Section InitFacts.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word) (m : mem).
  Hypothesis NONE : forall a : word, (0x2c000 <= bv_unsigned a < 0x5f000)%Z -> outside (crt_written) (bv_unsigned a) -> m a = None.
  Hypothesis LIBC1 : rw_cells usegs m 0x5da58 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
  Hypothesis LIBC2 : rw_cells usegs m 0x5da60 [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                                     C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
  Hypothesis GOTG : rw_cells usegs m 0x2c448 [C8 (Z_to_bv 64 0x5da38)].
  Hypothesis GUARD : rw_cells usegs m 0x5da38 [C8 rr_guard].
  Hypothesis MI : mem_inv usegs m.
  Hypothesis IMG : bytes_at usegs m (bv_unsigned sp0) (img_at sp0 argv envp uid).
  Hypothesis GEOM : launch_ok run_la sp0 (ed_top run_draw) argv envp run_execfn.
  Hypothesis CEIL : ceil_ok sp0.     (* [comment removed for export] *)

  Lemma heap_init : RHEAP (ps_init (reservedZ usegs)) [] m /\ rw_cells usegs m RAUXV_CELL [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp))].
  Proof.
    apply RMalloc_ifaceP.RHEAP_init_proof; [| exact LIBC1| exact LIBC2| exact GOTG| exact GUARD| exact MI].
    intros a Ha. apply NONE; [lia|]. unfold crt_written. cbn. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma rauxv_ok_init : rauxv_ok m (bv_unsigned sp0).
  Proof.
    (* port727 (a worker): the donor's proof (Plain/RDriver_kit) over the new rauxv_ok; ours keep CEIL and rr_secret *)
    ltac2:(KReplay.run1z (kr_t_Drv_main_A ()) [] "#+2/p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000p,4RN__p,3sp0p,4argvp,4envpp,3uidp,1mp,3IMGp,4GEOMO8g001_S10g002:S11g003[S12p,1mg005@S13g005jS14g006HS15Q!s%1g006mS16O1O1S17O1S18O1S19O1S1:O1S1;O1S1<!tf%O2S1=g007RS1>g008nS1?Q1<g009TS1@!u-&O1O2O1O4S1AQ10Q11Q!tb+;3S1BQ!sk$;PS1CQ!t=%DO2g00;nS1Eg00=KS1Fg00=hS1GQ1<O1S1Hg00>Kg00?og00@jS1I!vQ&!u1%J!vR1g00BIS1K!sJ,4g00CjS1LQ1HQ!u+'DJS1MO2S1Ng00DhS1OQ1HO1S1PO3S1QO3!u=%R!u=3EH!wo0O2Q1EQ1FQ!tu$FlQ!t]3Q!tX0Q!t$,S!t$3HP!xq7O3S1TQ!v;$J4S1Ug00K[S1V!s{+g00M8S1W!s7+!uY+NUg00!t=$2S1X!yb%g00Q3S1Y!sT5RQS1Zg00T4Q!t+-O1S1[!tf84S1\O2!se+U0!uqBO2S1]O7S1^!uv%_!uv3VS!shBS1`g00X6S1a!z,,4S1b!sp3Y:!wMDa!u='!sh$c!se,Q1\g00Z]Q!y|2dO4S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2!tS$AQ1jg00\Ap,4CE__!~:+1mQ1=O4S1kf!sM&!sV$RQ1iQ!s:%!s1%0Q1SQ1h!s:&!s1%0Q1_Q1g!s:&!s1%0Q1bQ1f!s:&!s1%0Q1cQ1e!s:&cQ1eg00^3!#3fE!#3\$6Q10g00_`S1lg00`:S1mQ!}j'`XS1ng00a8S1oQ1GQ14!}x$O1S1pg00aX!t/@!vg$5O2S1qO1S1rO2Q13Q1<Q1JO2S1sO3S1tg00c>S1uQ1sQ1CQ!#4a3!s%~!s%3;O1S1v!uU%wO1!s/%x!s/%!s$3S1y!s?9!s$?S1zO2S1{!yO&tQ1{!x#&tQ1{g00cZ!x#@!wy%5Q1u!wi$!wl&eHS1|Q1D!s7$!#7;+g00ee!{X,2S1}O2O2!w'/g00gDS1~Q!s%&5Q!#8i%20O1S2!s0$2O1S23!u8&2Q1`O2!tW&!yP%giS24Q!#36&!}:A6S2!u3%sg00iKO2S26!v&%25Q26!v&%!s1$g00jF!s|If1O7!v0'=g00klS27!sa$!#6Q128O2S29!u9$g00mO!sK6Q1lQ1mQ28!w#'BQ!vz,}!vZ$~!vC+:O2O2S2;!sI$CQ19O1S2<Q!|A$o5S2=Q1[O1S2>O1S2?!wC%ng0104!tE22S2@O1S2AO2Q2<O2O3g011V!vh>!tw&g0137!sM?S2!u=+Bg014US2C!y8+Q!s2$!y6'Q1nQ1oQ1!sh12S2DO1S2E!yP&6O1!tn&5QS2F!sr,1uQ1MQ!t+-O2Q!sF$!t-%!sF/!t@'g017BQ!#?T+!{{$!sM$1=!sD$85S2G!xD$18QQ1<!tJ$2g019:S2HQ1HQ1m!#3Y$O1Q1LQ1Hg019V!#:j12I!sB+:Zg01;Z!sG3JO1S2K!sL+<WQ!s9%L!s9+=!s9'M!s9+>!s9'N!s9+?!s9'O!s9+@V!s9&P!s9+AU!s9&Q!s9+BT!s9&R!s9+CS!tt3S!sB%Q!#>5/!#@n+!we$x!wy%T!s?4!~P%~!s/-!{'&UO1S2VO1S2W!~C'S2X!sf:!s%/~Q!#5{&!s$-2S2Y!sb=~!tG/ZO1S2!|-$\!sa']!sa6!#49$^!sG%_!sG'N!s/4!u%&!#9s$!s25Q!#A5/!s8;!st+]Q1PO3S2`O3!s$R4S2ag01DVS2bQ1mO1g01E6S2cg01ETS2d!|s$mQ1F!s+$L!s+$!#3]$9!v7%e!s<%g01F3S2f!s1&OS2gf0Q1MO4!s\-!vv$2^O1S2h!sd%i!sD&!s_+nS2jQ2gO1!sd5~Q!s\'k!s\/Q2jQ!sZ&O1S2l!tE8~!tE&m!sK%n!sg4lO1S2o!tC8!sZ&p!sZ4oO1S2q!u];!s[$r!sb%s!sb4qO1S2t!t>8!sZ&u!sZ4tO1S2v!sZ423O1S2w!sU4vO1S2x!t182!t1%y!sZ4xO1S2z!sZ8!}#$S2{!sZ4zO1S2|!sZ12<!sM4|O1S2}!u45!~1$~!sU4}O1S30!tX7!#CZ%31!sZ330O1S32!tX2:!sM42O1S33!t%57O1S34!sU43O1S35!u/5!t<$6!sU45O1S37!sU5ZO1S38!sU4!tC$9!sU2D!sM49O1S3:!v,8!sh$;O1S3!w;43:O1S3=!t[5!v_$>!sU4=O1S3?!sU5VO1S3@!sU4?O1S3A!yD8UO1S3BO1S3C!s]4AO1S3D!t45[O1S3E!sU4DO1S3F!sU5!x5$G!sU4FO1S3H!sU5WO1S3I!s7'\!vb1~!wf$!yn%J!sy4HO1S3K!sy+OQ1mO1!#6\E!s$h!#6z$g01GMS3LQ!#7N%Q1[!u803B!u3%M!uh-\O1S3!#8s$mQ!s/+1CQ1!y,$O!u@3S3P!s9'i201rn01120000!s'$!se'M!s/-!sf,S3Q!s,%RO2Q2d!#Ep%1nf0O1!#EH&!#I#'3SQ1nQ3L!sO$[Q!#7g%!s%'3K!wP'T!s,%UQ3Ti214rseq!tb$1!tb'!#Ce$i221npB0122Q1[Q3LQ3L!#S5-TQ1EQ1U!#@0-!#?}0!#Vx%Q!#Vs3Q1Zf0!#VZ8O2Q1]O7O1O4S3V!t=/Zf1!sY9Q1dO4S3WQ24f2!#KHH3X!#JK'Q27f3!#Ix2!#LR%S3Y!#J&&7f4!#JE4!#G}&!#It$2<Q1nQ2=f4!w/$2O2Q!#IC,S3Z!x++!#><5!#>/&!|,'gf7!#6m/i!|L32gO1!sJ2!#=V1l!sE2!#=41o!sE2!#<w1q!sE2!#<Z1t!sE2!#<E1v!sE2!#<51x!sE2!#;x1z!sE2!#;c1|!sE2!#7F1}!sE2!#;K030!sE1!#;6132!sd2!#;-033!sd24!sE15!sE2!#:f037!sE2!#:V039!sE1!#:N13:!sd2!un13=!sE2!#9~03?!sE2!#9n03A!sE2!#9V03D!sE2!#9F03F!sE2!#9603H!sE2!#8~'Zf5!#bB93!#7/&!#9/13K!sr+!#9#~!#9#:Q!#8z+f5Q!#8$+!#7{1!#7]$O2!#7L$!#7?,f5Q3UQ3T!#6o832HLpB1123i242SB!s2$4i251G!s1$5i263RND!s3$6i274AUXW!s4$7f0!#7Ckg01GmS3\!wa;]O2S3^!#7O,_!tI-3]!#77%`Q24Q!sk'!#78Ca!#78-!s]$!#ZX13b!#7<'c!#6H%3b!#7&:Q3\!#;'$d!#7-4eg01HMS3!ye$!wd,U!#7Z$pB0123!s+$4!s+$5!s+$6!s+$7!w%oHgS3g!w%;hO2S3i!w%-j!w%/h!w%&k!w%$g!w%Jl!w%1g!w%5m!w%+n!w%'m!w%=!#P%$3o!w%5pQ!v|3T!v|Gi281b!|$$801020101fLfCf9f7f6O5pB2128Q1oQ1HQ2!#[>$Hg01IGS3qQ3RO4O2g01K0!s@%Q!s;'6!#<g0Hg01KOS3rf0Q1[Q1\!}_02?O2S3sO3S3teQ3tg01MCS3u!sg$mg01M]S3v!#D^'!s-'3v!#AW%3v!sP%Q10g01N7S3w!#n^'1OYS3xQ1Lg01QLS3yg01RmS3zQ3qf3O1O1Q1OQ3yO1O3O4!#oC/f3Q1EQ3rf2f1f0O3S3{O1S3|!sM2Q1Bf0Q1DO2S3}Q1>g01TN!#\/-3~O4S40!#_L$g01UnS41!#nr%O1Q1=O2S4!#_k'=f3!#_x+Bf3!#d6&!vg&Q3{O2O1O2S43!wA$WX!x^$C!#je$44O2S45!sh,=Q3}!sv/0!yG$Q!sI/Mf0O2Q2Gf0!s=$!s$%S46!s1'O2O2i293rnd!yJ$9!yj&0O2i2:2vs!s4$:O2i2;2av!s4$;Q1TQ3u!wzHQ!wu+Q!wp$Q3yQ!wf$Q1T!wg3S47!wC2TQ!wX'!w%%!vh-Q1TO2S48!ut+Q1TQ43!uu'!uX1!uQ3!uK%f1Q3u!u%6!tU6!yB%3!yB&49!#uR$!te1!tZ2!xI249!xI%!toGQ1[Q!|0'!t_@2Q1[!t`%:!t`V:!t`EQ1\g01X5S4;!tT=1!~U'S4<O1O4S4=!sP2BQ1\!|T%4>Q!|A%?!tuL<O2O1S4@!tx,!xr+4>!{e-Q1\!{f6Q1\!{g$Q1\!{h0A!s/'BO2S4C!|}$XPg01Xk!#yi0g01Z\g01\CQ12!zq&g01]lO1p,1mO5!{I:!#:8%T!#5b$!{L,g01_[O3Q4;Q4=Q4C!#Or+3VQ3WQ3XQ3YQ!#LL2HQ3rQ2af5Q3[!#A?22=f5!#M9%3Q1l!}F$HO1S4D!$&-$Q1!#g#,2eO2S4!#EE$HQ!#l5&!sC'iO2S4F!sC'K!sC1kO2S4G!sC'L!sC1nO2S4!t9'!#l@&!sC'pO2S4!t9'!#lJ&!sC'sO2S4J!sC'O!sC1uO2S4!tV'!#l^&!sC'wO2S4!tV'!#lh&!sC'yO2S4!tV'!#lr&!sC'{O2S4!tV'!#ls+!sC%<O2S4!tV+!#m/92~O2S4!t_'!#m3131O2S4!t_'!#lh12:O2S4!t_'!#lI134O2S4!t_'!#l'136O2S4!t9'!#l#+!sC%8O2S4U!s:'!w'1!}2%V!sC93!ug$W!s:'!t|13>O2S4!#lw5!sF'@O2S4Y!sF=CO2S4Z!s:'Y!vl93EO2S4[!sLCGO2S4\!u<:IO2S4!#oT1Zf6!#D@94^O2!sf1JO2S4_Q2`O3S4!#nbT!s$V!}U&3LQ4Df6!t\1MO2S4a!s:1NO2S4b!s:&!s/+!sC&OO2S4cQ1P!t+'S4dQ1Pn010!s#$201!#^\%!vY%QO3S4e!tU$!#D&&!s+$?Q1<f0O2i2<1zpB012<S4f!#YS@Q2aQ1MO4S4g!s@'!#YW7!sN,h!sE'!#Y[2!sI,!sh+!#Y_2!sI,j!s@'!#Yc2!sI,!t-+!#Yg2!sI,l!s@'!#Yk2!sI,!up+!#Yo2!sI,!tt+!#Ys2!sI,o!s@'!#Yw2!sI,!u?+!#Y{2!sI,q!s@'!#Z#2!sI,r!s@&!#Z'3!sI,!v,+!#Z/2!sI,t!sl'!#Z32!sI,!vP'!#Z73!sI,v!sI'!#Z;2!sI,!vs'!#Z?3!sI,x!sl'!#ZC2!sI,!w>'!#ZG3!sI,z!sI'!#ZK2!sI,!wa'!#ZO3!sI,|!sI'!#ZS2!sI,}!sI'!#ZW2!sI,!x+'!#Z['4^!s8'!#Z@2!s['!#i@/50O3!s$~!s$&!#ZD46!#ZDC4O3i2=2LRpB112=!#Yw$!#Yq$!#Yl$!#Ye$!#Y]'3_Q3`Q3aQ3cQ3e!#A-7Q3\Q3]!#A//3dO2O3Q2cQ!#@V%HQ1lQ4!yY%HQ!#@q4!#@f4!#@[4!#@P4!#@E4!#@:4!#@/4!#?|4!#?q4!#?f4!#?[=!#?P4!#?E4!#?:4!#?/4!#>|4!#>q4!#>f4!#>[4!#>P7!#>E7!#>:=!#>/=!#=|4!#=q'3^!s8'!#A7'!uT+!#;w&!#;l44cQ!#;4$O!|K$!#cm~!#cm/S5!#?M&!zP'f!#<t&!zO+!#@;%3Q1<Q2KO2O2S53!sK'G!sK7L!sK%4!sK'H!sK7M!sK%5!sK'I!sK7N!sK%!#?d&!{C+!sK0O!sK%7!sK'K!sK7P!sK%8!sK'L!sK7Q!sK%9!sK'M!sK7R!sK%:!sK'N!sK7S!sK%;!sK'O!sK6!|V-!sT%<!sT'P!sy7T!sK%=!sK'Q!sK7X!sK%>!sK'R!sK7Y!sK%?!sK'S!sK7]!sK%@!sK'T!sK7_!sK%A!sK'U!u]7!x3&B!sK'!}w'!s8,W!s]7!uA&C!sK'X!sK5!~%%!sN%!#6Y'!#3e&!s8,Z!t,7Y!wC2!#78&!~U+!s8,\!u#4!~L>!t2/!vb&FQ!~0,S5GO!}KDH!s,%I!s,%J!s,%K!s,%L!s,%M!s,%N!s,%O!s,%P!s,%!$#+$5R!s,%S!s,%T!s,%U!s,%VO!t=+pB0128!#:I&K!u;$lQ4DQ!~z4!#:L4f0Q!sq=L!sqP!#;?4f0Q!t}%!t/;M!t/b!#<H4f0Q!vG%!tE?N!tEt!#=g4f0Q!x#%!t[CO!t[~!t['!#?D4f0Q!yu%!tqGP!tq~!tq=!#A74f0Q!|%%!u/KQ!u/~!u/O!#C@4f0Q5P!uAA!uE5RQ!uE~!uE`!#E_4f0Q!#5'$!s$E!u[1SQ!u[~!u[r!#H<4f0Q!#7y$!s$I!uq0!#He/!uz~!uz~!uz$!#K84f0Q!#;6$!s$M!y'1TQ!v/~!v/~!v/;!#NA=f0Q!#>a$!s$Q!vN1XQ!vN~!vN~!vNV!#Qi4f0Q!#BJ$!s$U!vd1YQ!vd~!vd~!vdh!#UO4f0Q!#FI$!s$Y!vz1]Q!vz~!vz~!vzz!#YK4f0Q!#J^$!s$]!w81_Q!w8~!w8~!w8~!w81!#]]4f0Q!#O1$!s$a!#=|0!#KD~!#KD&!#b,~!#b,~!#b,K!#]|+V!s73!#W2&!#Vw4!#VaF!#VEEf0Q!#UZD!s$e!yL1!#=h~!#=h~!#=hg!#hS~!#hS2!y_,!yMrQ1N!yN&S5W!xS'S5XO3!s$w!yT/!#jO&!yW~!yW~!yW~!yWx!#o+4!yi,Y!s7+!xf~!xf+!#o_0!xl~!xl~!xl~!xl~!xl/!#trL!y>,[!s7+!#31+!s$y!yF1!#Hd~!#Hd~!#Hd~!#Hd/!#{1~!#{1~!#{1Hf0Q!#zY~!#zY0!z:+3f!z-%O2Q5Fg01a^S5YQ1]O1S5ZO6Q5EQ5Y!#rN/1S5[O6Q5DQ5Y!#sI%1O6Q5C!sO$XO1S5\O6Q5B!s6$NO1S5]O6Q5AQ5YQ2_O1S5^O6Q5@!s6$!t7$_O6Q5?!s6$YO1S5`O6Q5>!s6$!sv$aO6Q5=!s6$TO1S5bO6Q5<!t-$W!tg0cO6Q5;!sO$SO1S5dO6Q5:!s6$RO1S5eO6Q59!s6$QO1S5fO6Q58!s6$PO1S5gO6Q57!s6$OO1S5hO6Q56!s6$!u?$iO6Q55!s6$MO1S5jO6Q54!s6$LO1S5kO6Q53!s6$KO1S5lO6!#xA0I!#u&$m!sI$IO1S5n!$Y&$!$H_1!~V~!~V~!~V~!~V~!~V~!~V9!$Dp~!$Dp34dQ!$CQ2!$C9:!$C$4!$Bj4!$BY4!$BH4!$B74!$A~4!$Am4!$A\4!$AK4!$A:4!$A%4!$@p4!$@_4!$@N4!$@=4!$@+4!$?s4!$?b4!$?Q4!$?@4!$?/4!$>v4!$>e4!$>T43]Q!$>$~!$>$4P!$=],epB012=!s+$!#9C$!$l263jQ3kQ3lQ3nQ3pQ!$=V8gQ3h!$=V0o!$=V~!$=V~!$=V~!$=V~!$=V~!$=VNi!s8'!$=V,!$=2+!s$~!s$$S5o!tN'!yy&!$=#4!$<l4!$<Y4!$<F4!$<34!$;x4!$;e4!$;R4!$;?4!$;+4!$:h4!$:U4!$:B4!$:/4!$9t4!$9a4!$9NF!#aB{!$8a6!yW45F!$Cc/pO!xrDq!s,%r!s,%s!s,%t!s,%u!s,%v!s,%w!s,%x!s,%y!s,%z!s,%{!s,%|!s,%}!s,%~!s,$6!#7[,!#m=0!$8N-!zI3!#5D4f0Q!sq=L!sqP!#674f0Q!t}%!t/;M!t/b!#7@4f0Q!vG%!tE?N!tEt!#8_4f0Q!x#%!t[CO!t[~!t['!#:<4f0Q!yu%!tqGP!tq~!tq=!#</4f0Q!|%%!u/KQ!u/~!u/O!#>84f0Q!~K%!uEO!$8N-!uE~!uEV!$8N8x!uWEO!u[4!$8N-!u[~!u[h!$8N8w!uiE!s$'!uq0!$8N8!uz~!uzz!$8N8v!v+E!s$/!y'1!$8N-!v/~!v/~!v/1!$8NAu!v>E!s$3!vN1!#yd-!vN~!vN~!vNL!$8N8t!vPE!s$7!vd1!$8N-!vd~!vd~!vd^!$8N8s!vbE!s$;!vz1!#nh-!vz~!vz~!vzp!$8N8r!vtE!s$?!w81!$8N-!w8~!w8~!w8~!s8%!$8N6q!w-E!s$C!#=|0!#KD~!#KD&!#\}~!#\}~!#\}K!$8N~!$8NF!#UZC!s$e!yL1!#=h~!#=h~!#=hg!$8N~!$8N~!$8N4!yN$S6!$md+62O3!s$w!yT/!$8N3!yW~!yW~!yW~!yWo!$8NH!xf~!xf+!$8N9!xl~!xl~!xl~!xl~!$8Nc6!$1F~!yF4!#Hd~!#Hd~!#Hd~!#Hd/!#v%~!#v%~!#v%Hf0!#v$~!#v$1!z:+!$8N%oO2Q5FQ!$8A'!$80:!$8$&!$7x&!$7p&!$7h&!$7`&!$7X&!$7P&!$7?&!$77&!$7/&!$7#&!$6w&!$6o&!$6g&!$6_&!$6W&lO6Q5mQ!$64~!$64~!$64~!$64~!$64~!$64Hi!$64~!$6441P!$64~!$64~!$64~!$64~!$64~!$640h!$64~!$644!%L~%!$69R!%wB1MfDf:f8f7f1O6!%wD&!#5W$^!$6F%!%v_&!%M>$!s@%4<O3g01cMS63!s9'D!%ko2f0O1O4i2>1l!tJ$>fM!%mX&!sx$f0O6i2?2H1!tG$?Q4;Q4?Q4BQ63Q2bQ1pO1S64Q1dQ64!&e|/f0O!uQ%>fC!v,$pQ1>!$G8$g01ci!&f?0O2S65O1S66!sL/eO!sL3O1S67O3S68g01g5!sE26!tP0Q68O4Q2bg01h_S69O1!%z4$i^!u,$pB1000S6:Q1mQ64!u6$0Q11f4f3f2!u%%!%r8$!%xL&f5!sB%O4!s3&!%wT%!&Z'%f2!%pH$f1O4O2!t,';!s|/f1!sb%4f3Q1Bf!&Zg+f!&qO$2f0!&<K$!t:&!tT&2f!%u`$6<!s|%Q6<!s|&6!sN%!s|%6f5Q1Bf4!s|,3!s|&2!t`,g01j@!t\'f0O5f1n20!%aE&!%Tf$000i2@3bs!%rN$@i2A3bs1!s3$Ai2B1a!s1$Bi2C1m!s1$Ci2D4seg!%xg$DQ2bQ!w7$!v|/6;pB112@!s+$A!s+$!&0I$C!s+$Df0!x&/6Q6!{W$!%s:1\Q66O4S6=!%sO4!&^R&66O2S6>O1O2Q67O4S6?!%rX$6=Q6?Q4?f!s1'63Q2dQ6>Q2d!su6!|&$!si%!uL$2f0Q2zg01keQ65!z,3!tR'2z!{4%@!s_$Q63Q1!%Es/g01mHQ14Q1vO1!s<$<g01n1!{124S6AO2O2!sd$!t4+6@Q1>!}j%!#CK$f0Q6AQ5YQ6A!t_2!sQ$!s=%4f0i2E1R!}y$E!s+'012Ei2F2_H!s2$F!x|$2n201!xz+!s/&!sX$!#4$$?!s2%Q2cQ1mQ3sQ1m!%wX@f0O!%yA+!%v\%!t>$<Q4;!%}P0B!s+$!&fA'B!x@&6!&CY&O2S6BO1S6C!s@/e!&el$6DO1S6EO2Q!&fj$O2S6FO2S6G!tb,6F!t,&3sO2S6H!tf&S6I!tT/g01noS6JQ29!%rS$6KQ1D!sx%L!ss-K!%yM+S6M!%yP+6KO2S6NQ2GQ6K!sE&OO2S6PO2S6QO2S6RO2S6SO2g01oLS6TQ2@O1S6U!sh&2AO2S6VQ6TQ2>O1S6W!s?'?O2S6XQ6TQ!v$%Y!tB'CO2S6Z!s?$!v#$[!s?'EO2S6\Q6TQ1qO1S6]!%{F&rO2S6^!t2$!sX$_!t2'!sX$`!sX$!$Hx%f7Q1[Q6KO3O2S6aO1S6b!sm'nQ6a!{W%cg0201Q3SQ44O2S6dQ2GQ1MQ3SO2!sT&44!%|c%M!v6$!#4?$!#6#&e!sK&3SO2S6fg020YS6gg0215!s|%f1O3pB!#4L$G2H!#43$GS6hQ6fQ6g!t3'!t$/!sF$i!zd$mQ1Og021YS6j!&,u$6jO1g022ES6kQ1mg022cS6lQ1mf!x\$mf1g023AS6n!%e7$4g023_S6o!s5$g024=S6pg024aS6q!s;'5LS6rg025kS6sQ6sg026KS6tg026kS6uQ!sQ&Q6rQ!sG$Q!sB$7OS6v!tU%8:S6w!u$$6O2S6xg028]S6yg029DS6zQ1mQ!sG&!&Pe%2S6{g029gS6|!s>$CQ1yO1S6}O2!&#E$2:JS6~O7g02:jS70Q6sO1Q!t\9Q!tW$Q6xQ6yQ6{O4Q6~O7O8g02;L!sW,tO2S71g02;nf0f2Q3fQ3LQ3\O2Q1lQ3Lg02<`f0f2O2Q3\O3dg02=!#D>$M!#:p%72i2H4__ffpB212Hi2I8__varmap!s8$Ii2J5__wit!s5$Ji2K4__x!#:&$Ki2L4__x!#3X$L!xU'uf0Q6Jf1Q6!&vE%uf1f2!y+0K!s+$Lf0Q1=Q!&6Y,!s/$ILO3i2M7__arith!tG$Mi2N6__sat!#5_$Ni2O!s6%7!s6$Oi2P5cstr!&;F$Pi2Q!s5$4!s5$Qi2R!s5$3!s5$Ri2S!s5$2!s5$Si2T!s5$!#BC$Ti2U!s5$!#6w$Ui2V4cstr!s4$VQ4;Q6GQ6SQ6UQ6VQ6WQ6XQ6YQ6ZQ6[Q6\Q6]Q6^Q6_Q6`Q6bQ6cQ6dQ6eQ6hQ!{q,mQ1LQ6jg02=kg02>WS73Q1mQ2gO2S74g02?@S75g02?lS76Q1mQ74Q!s/&!sP%oO2S77!s4'lO2S78O3O3g02@US79!wB%O!|u$O3!}#'Q!|z$Q6mf1Q!|z%3O2O4Q!|c&Q6p!zP9!zg@!{Z%MO2S7:!zr$!|'%!&o$%2S7;!{&&Q!{_+!t5V!t&&{!sr4!|SDg02AAS7<!s7%g02AdS7=!u1-DO2S7>Q!sH%!sN&{Q7;O3!sH&2:O2S7?O3O3S7@O3S7A!}M+O8Q71Q7!yc%H!|E%!|<%!|4%!|+%i2W4__x!#K<$WQ!xv,uQ1Mf2O2S7BQ7BQ1uf2!#Es%!#<z+f3f4!#<J,!#7b0!|`/!s+$Wf0Q6EQ6CQ1=f6f7!&DC%M!|H%!|>%!|5%!|+%!{{%!{r%!{i%!{`%!{X-IQ6R!{Xd!s%;LQ6jQ75!{E1zO2!s71xO2S7C!s:1vO2S7D!s:1tO2S7E!s:%g02BGS7!&cK$2C0!s-&Q!zW+G!s\'qO2S7HO3!sr'F!s+$GQ77!s:,8!t71!&rV%2S7IQ74!#Q0$S7!%Cq,Q79!}9?!s+/!}@$6O2S7Kf4!s5&:O2O4f2!sI08O2f;Q!#;W'O4f1!so67O2S7Lf;!s5&;!so$3!sI09O2f5!so/!~bb!~W/3BO2S7M!|/&S7N!~Ug!t$$2^O2S7O!t$+P!t$mVO2S7Q!t$+R!t$m!y9$S!t$+T!t$`!#6Y%8O2S7Ug02CoS7V!#4g/!s+&SQ7QO3Q7M!#4r'1!',k+!t[+W!t[f3;O2S7XQ!tV9@Q!#6h-2<O2S7Y!u='!zg$Z!|:%OO3Q7Y!tj+!wFa!#89%Q7XO3!wQ$!#C;$!#CA,2ZO2S7[Q7>O3Q7U!tFj[!t;$!w5%zO2S7\!#:LO!vR&A!vR&7>!v[03SO2S7]Q!vP%!uO$g02DV!sQ$]Q1<O3S7^!#:6,!s$/!#:BF!#::$i2X4__x!#RA$Xi2Y4__x!#^`$Yi2Z4__x!#^h$Zi2[4__x7!s4$[i2\4__x8!s4$\i2]4__x9!s4$]i2^5__x10!s5$^i2_!s5$!#Dv$_Q!#8rDuQ1Mf:!#L9&f!{f$!#MJ%f!z>$`Q7`Q1!#52$!#Qw&Bf<f=O2f>O!'6Q/!sM&;!sM+!#<Y/6!#6=$a!#<\%!&Zl$f8O2O2f<!&Z]'!#Q=$f6!s9$6JQ6Jf:Q1DO2f;!#Fs&;!xq$!sO%Q1Bf8!t509!uD$!#=h&!sA'|Q3S!sh%!#R:%!#>#1!s+G!#>K1!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_f0Q2E!'95-!'9a-Q2AQ28Q2BQ1sQ2?!#?M+4f9f=f>f?f@fAfHOC!#?YcLQ6Q!#?Yo!#?M/g02E9S7b!s1&b!sH$DO2S7cQ7DO3S7d!#>+&!sB$7cQ7EO3S7e!s=4!#>t,7!sC48!#?95IO3Q74O3S7f!#>kQ!#=E$!#>R'7Kf3Q7L!#>F;5O2f7!#={+S7gf7!sA&4O2S7hO4O4S7i!#>8k2[O2S7j!#9U'k!#<4e7[!su+l!#='lUO2S7m!t$+n!t$C!#?QbjQ7V!#7|&]Q7X!#<r,o!#<r`{!#<g9!#98'!s;/mQ7[O3Q!#L8$!sJ'Y!t^%!#<r4S7p!#M|M!#<d&z!t>,6xQ6{O3S7q!s}$S7rQ7>!t,+!#:=X!#:5$!#:,$!#9}$!#9u$Q!#9/=6O2S7s!s3&!{a$tQ7tQ7_!#8Y%:!#6x%8O2O3S7u!s=&6!#8p87!#9u$v!#8p09O2O2!#7{$!#8p&!sg%6JQ7a!#A0%w!#cR%!#7qpf0!%'`-f;!#af+O1S7xQ2A!#7R+28Q1=f3f6f7f9f:f@O=!#7QcMQ6P!#7Q|Q!#OH+!#O=%Q7HQ!#N#&!#661S7y!#M~=7hf7Q7K!#Mm$!#5m&f!#6c8!#6X$f7Q7g!#5}$z!#5}B!#LWD!#JuD!#J=D!#I&a7q!#G690O2S7{!#G63S7|!t>a{!~y$!#G-&S7}!#G1OrQ7Y!#I9$!#FX7!#3=z7s!s%&!~g17vf9!#Dz0S7~!#D9%4f5!#D9'6!#D9$7O2O2S80Q1uf7!#J/$8!'TN$BQ7w!#o#+!~lt!#CG>!#CA$!~d$4!#C9%AfHO=S82!~gdNQ6O!~gYp-0Q!~jH!#B8'C!#B8+!#C1'e!~~-!sU2!#Zf0!#BW,!#BY<!#AOD!#@oD!#@BD!#?bf!#?&Cg02FK!}sV!#Ai$x!}0&g02Fo!sU7f9O6!#SAD!#?4J!#C~%r!#R$7!~Pei2`4__p!#Q2$`!z7<7sQ!#>d'7u!#yW'f5!#On%!~x%7!#>a88f9!#OD'!#>^%!s2$f;!#PP0MQ6JQ7v!s9%!#OSP!#OMN`f0Q2GQ1=!#~H$!#>QA<f@O?!~j`!#>Jm!#=f,!#<p~!#<pp!#;zD!#;MKrg02GS!#;D~!#;D=7~Q80Q81Q2GQ7w!#:JuQ!#9k`!#i/$!#i5%!$//:!$,@'!$/$'eQ4@f0O6!se/O!#xy$=i2a2V!t9%ai2b3RS!#xV$bi2c2H!s2%ci2d1!w8%di2e2L!$1L$e!s+$!#yZ$!#^|$F!s+$5!$1R'!$7N+1!$1R,>i2f3SBL!s3$fi2g2T!ww%gi2h2P!$2K$h!sk'1!$2?8B!sL$6i2i3_H!#sl$i!tF?0!u2$j3_H!#}U$j!sSC!s+$7!tT+!sy<k3_H!#6Z$k!u%?!sS%l3_H!s3%l!sSC!vo%!$5=ABo").
Qed.

  (* [comment removed for export] *)
  Lemma stderr_init : rw_cells usegs m RSTDERR (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE 0x5de98 0 2 (Z_to_bv 64 0) 0xffffffff (zeros 80)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_Drv_main_A ()) [] "#$CEp%1p%2p%3p'2g02H:g003[S10p,1mg00;PS11g006HS12Q!s%$g00gDS13Q!s7'Q!s2,3!s+13!sU%6mS14O1O1S15O1S16O1S17O1!s9%8!s/%!s$3S19g00CjS1:g01QLS1;g02Idg00a8g00=hS1<g005jS1=!tZ-!t7&>O1S1?O1S1@O1S1AQ1:Q1Ag02KES1BQ1@Q11Q!t]%Cg02KhS1D!s<$CO2O3S1E!sW%Q!sR$g00DJS1FQ!sJ&F!sJ%G!sJ'!s/~!s/~!s/3!v4+2!s%-5!wX,!ut'!sH23!xq1!xh+!s>+!wQ$H!xF,I!s,%J!s,%K!xe1O2O3!t_:3Q!yP%LO1S1M!t`2J!sa%S1N!sd7!y'&O!sW'O!sR%P!w6~!w6E!s/~!s/~!s/~!s/2!xm5!s%+!x>&QO1S1RO1S1S!za:!s[/!z$2S1T!z'/!yN+P!t{j!tr&U!tf>2!s%13Q!|&'V!ty1O!|#>3Q!{w%W!t62V!sY1!uLh!t=%!~%+!~q9!uQ/!#8X-!s%%MO1S1XO1S1Y!si%S1Z!uc5S1[!uf>!s%+U!sZ/!tZ-Z!ur1E!urX!s/~!s/~!s/E!#5K~!#5Kz!xo+!xi+!~O&S1\O1S1]!xk-3!s%j\!zS5^!s95_!s93O1S1`!#9U$a!u51!ts/_!#:M&b!sJ=^!sJ'c!sJ:]!sE%d!sE'!t>+!s{+!s`+d!wXs!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/Jg00DhS1eQ1AO1O3!s$~!s$~!s$~!s$~!s$~!s$&S1fO2S1gQ1fO2Q1eQ1;O1O3S1hg02L[g008nS1iQ!#P'/?!#7H&jO1S1kQ1CO2Q1F!s%'TQ1[!s/$OQ1iQ1kQ1FO2Q1`g02NDg01FnS1lQ!s%~!s%~!s%Yg01FO!#;%4!s$~!s$VS1mO1O;S1ng02P0Q!#Wd$Q19Q1fQ1<Q1kO1g001_S1og00c>S1pQ19g005@S1qQ1kf0O2S1rO2g0185S1sQ1rg00;3S1t!sP%`XS1uQ1gO1O2S1vO2O2p,4NONEf1g02QZQ1oQ!s}$Q!sx%!sN$wO2S1xQ1sQ1wQ!sq$Q1u!wMV!s%~!s%~!s%~!s%~!s%Nm!zZE!s$~!s$~!s${S1yO1S1zO2S1{O2S1|O2!|G$!|22!#P^12Q1Q!sm1}O2S1~O2O2S20g02RA!sj$|!sp2g00`:S21f0i201xpB0120Q1}O1S2!sb$3O2g02Rj!s^$xg01HMS24p-0Q1xO2g00_`S25!s6%Q1xO3eO3g02SPS26Q21Q21Q1sQ21f0!t&'s!s=%g02T5S27Q1sf1f0O2O1i211y!sM$1!sS'wQ1wQ24!sm$wO2Q1{Q23g02TSS28!t-&!s%/1t!t:/!s19!sJ$!s%$4!tV%U9!ta+U\Q1t!t^&4O2i221m!s]$2i231n!s1$3S29!wK$9!th'9O2S2:Q1zQ22g02V@g01ETS2;!tg-uQ1u!tj;;!so'uf0O1O2!tw'yQ1}!sA'}O2O<S2<OBO<O6f0O4S2=Q!so$Q1eg021YS2>O1g01DVS2?Q!s3%22cQ21f1O2S2@g023_S2AQ21!sB$4=S2Bg024aS2C!s;'5LS2Dg025kS2EQ2Eg026KS2Fg02FKS2GQ!sQ&Q2DQ!sG$Q!sB$6kS2H!sB:7OS2I!w#%9gS2J!vS,Kg028]S2Lg028:!s>$4O2S2MO4g02:JS2NO7Q!t#9Q!sz$Q2Mg02GSS2Og02AA!s9$KQ!t3&}O2O3S2PO4Q2NO7S2QO7g02:jS2RQ2EO1Q!uG9!tAB!t'%!#ff1!s%>7O!~R?2SO2Q2LQ2M!tu&!ugCQ2O!tRR3Q!#^>$!tR=TO2!tL&O7O8g02;L!tR,FO2S2Ug02;nf0f2Q24g01GMS2Vg01GmS2WO2S2XQ25Q2Vg02<`f0f2O2Q2WO3dg02=L!t|$Ff1O3O4S2Yi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x!~v%7!sr$!#?4%f0O2Q1sf0Q1~O2S2Z!#6/%pQ2Sf1!sB%1Q!uU$2pB1000pB1127f0!#?n%3O2S2[f1O2i287__arith!tD$8i293Ha0!s3$9Q!|}$p-!s%3!}7%!|}$Q!},&Q2@Q!|t&Q2B!x99!|V;FoS2\!sB7f3O6Q2QO7Q!zyAg02VeS2]!tEN!{TW!#[M'!s5+!#tV5S2^!s,%_!{H4!uZ94O6O7O6!tv<!uL~!uL$!uX;!s+%RO!|I8`!s3/a!u`J5O6S2b!uc~!ucB3Q!u-1c!u-4b!wP~!wPH!#bQ42Q1X!wB1dO!wS2e!wFJ6!z$~!z$D!|K2!yw+YO1S2f!u?%gO1S2h!uU1O1S2i!uWJ7!uW~!uWG!y}+!u:&S2j!u=/k!u=J8!u=%g02WI!sG7O5O7!s$-8Q2UQ2Y!#9M$!#9A$!#98$!#90$i2:4__p!#9>$:i2;4__p!#BN$;i2<4__p3!s4$<i2=4__p4!s4$=i2>4__p5!s4$>i2?4__p!sz%?!#8a9of1Q!#:+'!#:/$_f1O2f!#Gy$WmS2l!#:/$!sH-a!sH$4O2Q!sC6c!sC?e!sC$5!sC9i!sC$6!sC9k!sC$7!sC-g020YS2mO2!s$,!#<&-!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f!#Ia$[!y-<13Q2g!{E3O!#=H$!s^42Q!yT/!sJ;1!#y%3!|[%!t4K!}J'!#3\2!sT03Q!#:s$O2!#Wu%2[O2Q2[f1O8!#>u$!#>n$g02XJg02YlQ1wO2eO3i2@2Ha!yK$@i2A1!s1%AQ!#Ao,[WQ10!#Z7$O3!#At$!#?C2g023AS2n!{p&!#?M&!}WFF!}%&K!}%+!|99!uN$FQ19O2f!#A3$8g02]<!s>${g01WXQ1O!v'$jO1S2oO2S2p!v-&~Q2pO2S2qQ!#Og+p!#N=/p!s=&27Q1p!#Ob&!sC$!#O]'{!sn$!#OG^!#N`':Q1zQ1}Q2<OBQ2p!s%$4!ss$pO2O<g0201Q1OQ2o!xT%1FQ1O!uB&F!s</2p!{k-!|P$p!sS'S2rQ2mg0215!sq%f1O3pB0!sR$012@Q!sG$!sz'!so/12@!#Dl4!xJPPQ2Lg02DV!xX-!u7$kO3!xWC2q!xO'i2B6__sat3!s6$Bi2C!s6%!sW%CO4!u4$v!u4$eO8g01X5S2s!uM$o!s+~!s+N5Q2;Q1mQ1mO3S2tQ2mO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2g02]gS3<Q!v7%3;Q!s2,:!s2-9!s2-8!s2-7!s2-6!s2-5!s2-4!s2-3!s2-2!s2-1!s2-0!s2,2~!s2-}!s2-|!s2-{!s2-z!s2-y!s2-x!s2-w!s2-v!s2-u!s2't!s5$4!wc%O2Q3<O4!s$Qg02^CQ1nO1e!so$?Q1AO1S3=!#oB$25Q3=g02_fS3>!sM$Q3>Q1hO1O3d!tH%g02aL!s9%2O9g01N7!#i|-nO4S3?f0i2D1H!{W$DQ3?eo").
Qed.
  Lemma stderr_wfile0_init : stderr_wfile0 m.
  Proof.
    exists (Z_to_bv 64 5), (Z_to_bv 64 0), 0, 0, (zeros 80). split; [apply stderr_init|].
    split; [vm_compute; reflexivity|]. split; [left; reflexivity| lia].
  Qed.
  Lemma stderr_wfile_init : stderr_wfile m.
  Proof. apply stderr_wfile0_wfile, stderr_wfile0_init. Qed.

  (* [comment removed for export] *)
  Lemma zl_statics_init : zl_statics m.
  Proof.
    unfold zl_statics, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI.
    split; [intros a Ha; apply NONE; [lia| cbn [outside crt_written]; lia]|].
    split; [intros a Ha; apply NONE; [lia| cbn [outside crt_written]; lia]|].
    split; [exists (wz 0), (wz 0); let A := eval cbv delta [ZH_STATICS] in ZH_STATICS in (img_chunk0 NONE m A [C8 (wz 0); C8 (wz 0)] H; exact H)|].
    let A := eval cbv delta [ZL_MREPL] in ZL_MREPL in (img_chunk0 NONE m A [C4 (wz 0)] H; exact H).
  Qed.
  (* [comment removed for export] *)
  Lemma zl_statics0_init : zl_statics0 m.
  Proof.
    split; [exact zl_statics_init|]. unfold zh_diff0.
    let A := eval cbv delta [ZH_STATICS] in ZH_STATICS in (img_chunk0 NONE m A [C4 (wz 0)] H; exact H).
  Qed.
  (* [comment removed for export] *)
  Lemma adp_init : adp_cells ATX0 m.
  Proof.
    unfold adp_cells, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0. cbn [atx_n atx_head atx_f0 atx_a0].
    split; [img_chunk0 NONE m 0x3d6c0 [C1 (Z_to_bv 8 0)] H; exact H|].
    split; [img_chunk0 NONE m 0x3d6c4 [C1 (Z_to_bv 8 0)] H; exact H|].
    split; [img_chunk0 NONE m 0x5d810 [C1 (Z_to_bv 8 0)] H; exact H|].
    split; [img_chunk0 NONE m 0x5d814 [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] H; exact H|].
    split; [img_chunk0 NONE m 0x5d820 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)] H; exact H|].
    img_chunk0 NONE m 0x5d930 [C8 (Z_to_bv 64 0)] H; exact H.
  Qed.
  Lemma initflag_init : rdrv_statics m.
  Proof. exists ATX0. apply adp_init. Qed.
  Lemma dso_init : rw_cells usegs m 0x2d460 [C8 (wz 0x2d460)].
  Proof. img_chunk0 NONE m 0x2d460 [C8 (wz 0x2d460)] H. exact H. Qed.

  (* [comment removed for export] *)
  Lemma stage_init : stk usegs m RSTAGE (RSTAGE + 65536).
  Proof.
    apply (PERF_HEX__.stk_of_seg__ usegs m TgtO_example_large_fuzzer_ubsan_segment_003 TgtO_example_large_fuzzer_ubsan_seg_bytes_003).
    - lia.
    - lia.
    - intros a Ha. apply find_seg3__. lia.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - cbn. lia.
    - apply Z.leb_le. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros a Ha. apply NONE; [lia| cbn [outside crt_written]; lia].
  Qed.
End InitFacts.

(* [comment removed for export] *)
End WithCeiling1.
Ltac open_at_main AM :=
  destruct AM as (t0 & t1 & t2 & a3 & a4 & a5 & a6 & a7 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & t & P0 & pg & m & EMS
                 & MI & ST & TDa & ERR & TDb & LCa & LCb & MT & SI & G2 & HW & ENVC & DS & GU & GD & GOT0 & GCX & GSE & GFZ & GDF & GOT3 & GIN & GG & GFI
                 & INA & FIA & SEP & INI & FIN & EXL & SOU & SEU & SIN & OFL & SOF & SEF & IMG & WR & HP0 & NONE & Ht).

(* [comment removed for export] *)
(* [comment removed for export] *)
Section WithCeiling2. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Theorem main_to_P1_proof : main_to_P1_stmt.
Proof.
  unfold main_to_P1_stmt. intros sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM ARGC2 AM.
  open_at_main AM. subst ms.
  exists t. split; [exact Ht|].
  pose proof (bv_unsigned_in_range 64 sp0) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct VSP as (SPLO & SPHI & SP16). unfold sp_window_lo, sp_window_hi in SPLO, SPHI.
  assert (HC2 : argc argv = 2) by (unfold argc; lia).
  clear SEF WR INA INI GOT0 GOT3 GIN GD DS ENVC HW G2 SI MT TDb.
  destruct SOF as (sflags & smode & stail & bufb & SOF1 & SOF2 & SOF3 & SOF4 & SOF5 & SOF6).
  unfold file_cells in SOF1. cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length Z.of_nat Z.add] in SOF1.
  pose proof (munch_refl [(bv_unsigned sp0 - 6144513, bv_unsigned sp0 + -48)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
  rewrite HC2.
  carve_frame 80%nat ST.
  zidle_beginZ (bv_unsigned sp0) 128%Z MUz WMz.
  do 12 lstep.
  zidle_end MUz WMz.
  if_false.
  (* [comment removed for export] *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
    assert (NONE' : forall a : word, (0x2c000 <= bv_unsigned a < 0x5f000)%Z -> outside crt_written (bv_unsigned a) -> mf a = None)
      by (intros a Ha Ho; rewrite (MU a) by (cbn [outside]; lia); apply NONE; [exact Ha| exact Ho]);
    destruct (heap_init sp0 argv envp mf NONE' LCa LCb GG GU MI) as [HEAP AUXC];
    pose proof (rauxv_ok_init sp0 argv envp uid mf NONE' LCa LCb GG GU MI IMG GEOM CEIL) as RAUX;
    pose proof (stderr_wfile0_init mf NONE') as SWF;
    pose proof (zl_statics0_init mf NONE') as FLG;
    pose proof (initflag_init mf NONE') as IFL;
    pose proof (dso_init mf NONE') as DSOI;
    pose proof (stage_init mf NONE') as STG0
  end.
  apply evt_done. unfold P1.
  exists t0, t1, t2, a3, a4, a5, a6, a7, s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6. eexists. eexists.
  split. { unfold Drv_main_defs.RMAIN_RET, RP1, RATP, RMAIN. cbv delta [mkR]. reflexivity. }
  split. { unfold MFRAME, RMAIN, Drv_main_defs.RMAIN_RET. rewrite HC2. exact FR. }
  split.
  { unfold BASE, LO, ESTAT, RGOT_LLVMINIT. split; [exact ST|]. split; [exact MI|].
    split. { split_spine; hyp_by_addr. }
    split; [exact RAUX|]. split; [split; [exact GG| exact GU]|]. split; [| exact IMG].
    unfold lx_statics. split; [exact GSE | exact SEP]. }
  split; [exact HEAP|].
  split. { unfold RATP. replace (bv_unsigned (wz 0x3d7d0) + -164)%Z with 0x3d72c%Z by (unfold wz; rewrite unsigned_lit by lia; reflexivity). exact ERR. }
  split. { exists sflags, smode, stail, bufb. unfold file_cells. cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length Z.of_nat Z.add].
           exact (conj SOF1 (conj SOF2 (conj SOF3 (conj SOF4 (conj SOF5 SOF6))))). }
  split; [exact SWF|]. split; [exact FLG|]. split; [exact IFL| exact STG0].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Section Usage.
  (* [comment removed for export] *)
  Hypothesis FPR : @fprintf_diag_stmt PState.
  Hypothesis FWE : fwritex_stderr_stmt.
  Hypothesis FLS : stdio_write_flush_stmt.

  Theorem main_usage_proof : main_usage_stmt.
  Proof.
    unfold main_usage_stmt. intros sp0 argv envp uid ms VSP CEIL VARGV VENVP FITS GEOM ARGCN AM.
    open_at_main AM. subst ms.
    pose proof (bv_unsigned_in_range 64 sp0) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    destruct VSP as (SPLO & SPHI & SP16). unfold sp_window_lo, sp_window_hi in SPLO, SPHI.
    destruct VARGV as (VA1 & VA2 & VA3 & VA4 & VA5).
    assert (HCR : 0 <= argc argv <= 1024 /\ argc argv <> 2) by (unfold argc; lia).
    (* [comment removed for export] *)
    assert (Harg0 : exists arg0 rest, argv = arg0 :: rest).
    { destruct argv as [|a r]; [cbn in VA1; lia | exists a, r; reflexivity]. }
    destruct Harg0 as (arg0 & rest & EARGV).
    assert (Hnth : nth_error argv 0 = Some arg0) by (rewrite EARGV; reflexivity).
    destruct (argv_cstring sp0 argv envp uid m IMG GEOM 0 arg0 Hnth ltac:(clear - SP16; Z.div_mod_to_equations; lia))
      as (p & slack & HP & PLO & PHI & STR0 & SLK).
    rewrite HP0 in HP. assert (EW : Z_to_bv 64 P0 = Z_to_bv 64 p) by congruence. clear HP.
    pose proof (str_base_lo sp0 argv envp GEOM) as SBL. unfold argc, envc in SBL. destruct (img_at_end sp0 argv envp uid GEOM) as [IME TW].
    pose proof (bytes_at_bound _ _ _ _ IMG) as IMB.
    pose proof (proj1 (Forall_forall _ _) VA4 arg0 (nth_error_In _ _ Hnth)) as NONUL0. cbn beta in NONUL0.
    pose proof (proj1 (Forall_forall _ _) VA3 arg0 (nth_error_In _ _ Hnth)) as LEN0. cbn beta in LEN0.
    (* [comment removed for export] *)
    destruct (stack_pieces sp0 argv envp uid m IMG GEOM) as (_ & ARGV & _).
    destruct SOF as (sflags & smode & stail & bufb & SOF1 & SOF2 & SOF3 & SOF4 & SOF5 & SOF6).
    unfold file_cells in SOF1. cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length Z.of_nat Z.add] in SOF1.
    clear SEF WR INA INI GOT0 GOT3 GIN GD DS ENVC HW G2 SI MT TDb.
    pose proof (munch_refl [(bv_unsigned sp0 - 6144513, bv_unsigned sp0 + -48)]%Z m) as MU. pose proof (wmono_refl usegs m) as WM.
    unfold implM at 1.
    eapply (implM_evt usegs). 2:{ intros ms' H; exact H. } cbv beta.
    carve_frame 80%nat ST.
    zidle_beginZ (bv_unsigned sp0) 128%Z MUz WMz.
    do 12 lstep.
    zidle_end MUz WMz.
    if_cases Hc; zify_cond Hc; [| exfalso; rewrite ?unsigned_lit in Hc by lia; lia].
    (* [comment removed for export] *)
    lstep. lstep. lstep.
    pose proof (rd_u64s_g usegs _ (bv_unsigned sp0 + 8) _ 0 _ (Z_to_bv 64 (bv_unsigned sp0 + 8)) ARGV
                  ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length; lia); exact HP0) ltac:(unfold wa; f_equal; lia)) as RD.
    lstep. clear RD. rewrite EW. lstep. lstep. lstep.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
      assert (NONE' : forall a : word, (0x2c000 <= bv_unsigned a < 0x5f000)%Z -> outside crt_written (bv_unsigned a) -> mf a = None)
        by (intros a Ha Ho; rewrite (MU a) by (cbn [outside]; lia); apply NONE; [exact Ha| exact Ho]);
      pose proof (stderr_wfile_init mf NONE') as SWF;
      pose proof (adp_init mf NONE') as (AX1 & AX2 & AX3 & AX4 & AX5 & AX6);
      unfold RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0 in AX1, AX2, AX3, AX4, AX5, AX6; cbn [atx_n atx_head atx_f0 atx_a0] in AX1, AX4, AX5, AX6;
      pose proof (dso_init mf NONE') as DSOI; clear NONE NONE'
    end.
    apply evt_done.
    (* [comment removed for export] *)
    change (io_diag io (DUsage (nth 0 (argv_Z argv) []))) with (s_diag (St:=PState) (DUsage (nth 0 (argv_Z argv) []))).
    replace (nth 0 (argv_Z argv) []) with (map bv_unsigned arg0) by (rewrite EARGV; reflexivity).
    assert (ESP112 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp0 + -128)) = bv_unsigned sp0 + -128) by (apply unsigned_lit; lia).
    eapply implM_bind.
    { eapply (FPR (DUsage (map bv_unsigned arg0))) with (lo := bv_unsigned sp0 - 6144513) (canary := rr_guard);
        [ exact FWE | exact FLS | exact SWF | reflexivity | 
        | rewrite ESP112; exact ST | rewrite ESP112; unfold FPRINTF_DEPTH; lia | unfold GLOBALS_TOP; lia | rewrite ESP112; lia
        | split; [exact GG | exact GU] | exact MI | vm_compute; reflexivity ].
      rewrite ?ESP112. cbn [diag_args]. split; [reflexivity|]. exists slack.
      rewrite unsigned_lit by lia. rewrite zb_map_unsigned. unfold zlength. rewrite length_map.
      split; [exact STR0|]. split; [apply map_unsigned_pos; exact NONUL0|]. split; [exact SLK|].
      split; [lia|]. split; [right; lia| unfold GLOBALS_TOP; lia]. }
    cbv beta. intros [] st' ms' PO.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft & fc' & m2 & -> & MU1 & WM1 & MI1 & FRM1 & FREGS & ST1 & SWF1 & SSP1 & ->).
    rewrite (ret_pc_even _) by (cbn; lia). rewrite ESP112 in MU1, ST1.
    clear MU WM. lazymatch type of MU1 with munch _ ?mprev m2 => transport_after_call usegs mprev m2 MU1 WM1 end.
    apply implM_ret.
    (* [comment removed for export] *)
    step. step. do 9 step. step. step.
    try rewrite (ret_pc_even _) by (cbn; lia).
    step.
    release_frame FR ST1 (bv_unsigned sp0 + -48).
    apply evt_done.
    destruct SWF1 as (eflags & emode & ee & ewend & etail & SEF1 & _).
    destruct SSP1 as [GG1 GU1]. unfold got_ssp, ssp_guard in GG1, GU1.
    unfold at_exit.
    do 31 eexists. exists Ft, fc', m2, (bv_unsigned sp0 - 6144513), t. do 4 eexists. exists rr_guard. do 4 eexists.
    split. { cbv delta [mkR]. reflexivity. }
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp0 + -48)) = bv_unsigned sp0 + -48) by (apply unsigned_lit; lia).
    rewrite !ESP.
    split; [exact ST1|].
    split; [exact TDa|]. split; [exact EXL|]. split; [exact GFI|]. split; [exact FIA|]. split; [exact FIN|]. split; [exact GCX|].
    split; [exact DSOI|]. split; [exists ATX0; exact (conj AX1 (conj AX2 (conj AX3 (conj AX4 (conj AX5 AX6)))))|].
    split; [exact LCa|]. split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|]. split; [exact SEU|].
    split. { cbn [ps_so ps_init]. exists sflags, smode, stail, bufb. unfold file_cells. cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length Z.of_nat Z.add].
             split; [exact SOF1|]. split; [exact SOF2|]. split; [exact SOF3|]. split; [exact SOF4|]. split; [exact SOF5| exact SOF6]. }
    split. { exists eflags, emode, ee, ewend, etail. exact SEF1. }
    split; [exact GG1|]. split; [exact GU1|]. split; [exact MI1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Ht|]. split; lia.
  Qed.
End Usage.
End WithCeiling2.
