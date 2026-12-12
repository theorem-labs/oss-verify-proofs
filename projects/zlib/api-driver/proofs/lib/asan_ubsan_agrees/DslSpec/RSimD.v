(* [comment removed for export]
















 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio StepB RSim RSimProg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require OIdef.   (* J3 (e): OKH's per-stream invariant (qualified only) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_RSimD () := KReplay.lz_vm "#$\4I47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec6DState6dstate00C:!swb5RSimD!s+%;RSDat_pureGC!txc8DslMonad5pureD!vV=bool00C56Stdlib6ZArith6BinInt1Z3lebC!vUj4d_fe!ssnpcK!x}A1K!x}?1!tY\4!tV$Prelim4znth!uKk6d_prog!suk5sd_pc!xJ=add!v@@2!sD=8positive03!zjhPrimD6dsl_u8!zk=unit00!xd25Logic2eq01!~?\3Lib5ITree5itree!#32]!sq$Nodes4node00I:!tcd3Exc3exc00K!uXl1K!tfn2K!wzA1C!wz78eq_ind_r!yYd!#6@$4dmapC!tX;3fstI!yQ;0!~ka5Monad1M!tK=snd!u\j;!#3'$_!uc$!syi9d_pc!swrfe!swo:s!tqe!wp-4mret!#>k=N!y#^!#7z4liv!#;>k7d_arena!svk8d_blocks!#@Zo7wfield!s{q5RSDat!syp3eqA!swqRSD!sw\6Common3Dsl8Dsl!x^%aef_bit!x^k9d_sched32!tup9!s{$_ex!twl5d_cfg!umnalloc_n!sxk:s!sy,!vhjBytes3m32!#B1l>aef!tu&deny!#74j!wb$!#8-n>!zU+!s|r!wi&!s|o?s!s}2!#3Gn?!#Ol$getD_bi!#>se!#Op+bindD!yqm9dsl_vnote!#A+<app!|'p1sK4!#L<%7Strings6!s-%6s!s,$02!sG45Ascii5ascii!#Oy-!#Rh7!sFC2!tNC1!ufp5hex16!#>&mdigest!trqudecZ!#@nmsteps!#B]mn_ok!#8Dkd_n_liberr!w\nn_ski!|8q5s!w\o9d_last_rc!yQuN!tsd7DslRunD:count!#H=o3d_h!~q=list!#XtH!sKH1!t8B1!#7cl4mrep!#D0o;DSL_HANDLES!x@msnap_slotDC;!szb!#Hu/VMR4tgt!vpn3ret!trx2I!wmo6handl!#i2r=!#@D$bind_eq!#j5p!#?M'_R!t#p6mrep_R!wzt<!zr,!u$r9!w+%ret!#FHi<!#<[%!#GDn;!#<_$!#H?o!#<c+!s}o=!#<g&!#K9q!#;p%!tyr!#C@$!s{o8d_h!svi!#K&'4getD!#8LldtD_limits!szl9dsl_snap!#Lxm8fr_avail!vgm2MD!#qn<eqb!#=Qf6!v1%>DSL_VOP_DIGEST!#O3;4negb!tc,N!tc+Nat1N3leb!#sS=N0!#W{m7dsl_u64!y'mpass_fail!vvn=!vv'COUNT!uts32!#}J=t!y6o<!u>'LAST!#Dao8DSL_NONE!t|xIVE!t|p!t$$KIND_MAX!#Luo7lengthNC35stdpp4base6filterC4!s:%;list_basic!#J+$!s7%!sK'!xy&4Bool!s'$7Is_tru!#Z:<4andb!v?p6h_kind!#[T<orb!}il>kind_matches_u!vY'9decidable;!uw&_dec!#4d<eqb!|V<4to_N!zYwSLOT!tD=of_N!#34l9!#If$_at!u@n;!u@'OBJ!$'4;6option!#K0]!y{73h_p!swsn!swp4sr!sxr9ser_close!twth!#7wpsr_trunc!#<5vALLOC!#3FkA!#l0$this_repe!#yOq:!#DA&!#Oir!#A1%!s}r8!$68$!t{x32!s}r;!#5%'!t#rF!y&4!#M5h!z2'=dtD_serialize!#M=lvop_check!#LB\!$?y-7z!#?v$!tol?unreached_loopD!#>`;6!tGj!#;D'6modif!#{=d!#i}&sd_failed!sxon!#K@$!sxj8!sx$ch!#oYk7!svr8!uhs:!#]\$_max!#`[sA!zy2_R!|qa4RSim4rsim!sn\!$DO+5nexi!#:Vp2RW!svqQ!svq:!#d1$m!#d2l>!~2+!#a=o!~6+!s|o<!}A&!#d4s!tws=s!txv?!~F,!#=-p>dsl_!~G+D".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).
Ltac cbnp := cbn [Datatypes.fst Datatypes.snd].

Create HintDb rdmap discriminated.
(* ===================================================================== *)
(** ** The pointer map of a D-state and its projection laws *)
(* ===================================================================== *)
Definition dmap {A B T H : Type} (f : A -> B) (d : dstate A T H) : dstate B T H :=
  mkD (d_prog d) (d_pc d) (d_op_off d) (d_fe d) (d_cfg d) (d_repeats d) (d_terse d) (d_step_max d) (d_budget d) (d_steps d) (d_n_ok d) (d_n_liberr d) (d_n_skip d) (d_saw_liberr d) (d_last_rc d) (d_n_chk d) (d_n_fail d) (d_failed d) (d_alloc_base d) (d_out_bytes d) (d_out_written d) (d_digest d) (d_out d) (d_rng d) (map (fun b => (f (fst b), snd b)) (d_arena d)) (d_live d) (d_arena_calls d) (d_h d) (map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) (d_blocks d)) (d_bits d) (d_nbits d) (d_sched32 d) (d_alloc_n d) (d_t d).

Lemma d_prog_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_prog (dmap f d) = d_prog d. Proof. reflexivity. Qed.
Lemma d_pc_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_pc (dmap f d) = d_pc d. Proof. reflexivity. Qed.
Lemma d_op_off_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_op_off (dmap f d) = d_op_off d. Proof. reflexivity. Qed.
Lemma d_fe_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_fe (dmap f d) = d_fe d. Proof. reflexivity. Qed.
Lemma d_cfg_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_cfg (dmap f d) = d_cfg d. Proof. reflexivity. Qed.
Lemma d_repeats_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_repeats (dmap f d) = d_repeats d. Proof. reflexivity. Qed.
Lemma d_terse_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_terse (dmap f d) = d_terse d. Proof. reflexivity. Qed.
Lemma d_step_max_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_step_max (dmap f d) = d_step_max d. Proof. reflexivity. Qed.
Lemma d_budget_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_budget (dmap f d) = d_budget d. Proof. reflexivity. Qed.
Lemma d_steps_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_steps (dmap f d) = d_steps d. Proof. reflexivity. Qed.
Lemma d_n_ok_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_ok (dmap f d) = d_n_ok d. Proof. reflexivity. Qed.
Lemma d_n_liberr_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_liberr (dmap f d) = d_n_liberr d. Proof. reflexivity. Qed.
Lemma d_n_skip_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_skip (dmap f d) = d_n_skip d. Proof. reflexivity. Qed.
Lemma d_saw_liberr_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_saw_liberr (dmap f d) = d_saw_liberr d. Proof. reflexivity. Qed.
Lemma d_last_rc_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_last_rc (dmap f d) = d_last_rc d. Proof. reflexivity. Qed.
Lemma d_n_chk_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_chk (dmap f d) = d_n_chk d. Proof. reflexivity. Qed.
Lemma d_n_fail_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_n_fail (dmap f d) = d_n_fail d. Proof. reflexivity. Qed.
Lemma d_failed_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_failed (dmap f d) = d_failed d. Proof. reflexivity. Qed.
Lemma d_alloc_base_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_alloc_base (dmap f d) = d_alloc_base d. Proof. reflexivity. Qed.
Lemma d_out_bytes_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_out_bytes (dmap f d) = d_out_bytes d. Proof. reflexivity. Qed.
Lemma d_out_written_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_out_written (dmap f d) = d_out_written d. Proof. reflexivity. Qed.
Lemma d_digest_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_digest (dmap f d) = d_digest d. Proof. reflexivity. Qed.
Lemma d_out_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_out (dmap f d) = d_out d. Proof. reflexivity. Qed.
Lemma d_rng_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_rng (dmap f d) = d_rng d. Proof. reflexivity. Qed.
Lemma d_live_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_live (dmap f d) = d_live d. Proof. reflexivity. Qed.
Lemma d_arena_calls_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_arena_calls (dmap f d) = d_arena_calls d. Proof. reflexivity. Qed.
Lemma d_h_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_h (dmap f d) = d_h d. Proof. reflexivity. Qed.
Lemma d_bits_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_bits (dmap f d) = d_bits d. Proof. reflexivity. Qed.
Lemma d_nbits_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_nbits (dmap f d) = d_nbits d. Proof. reflexivity. Qed.
Lemma d_sched32_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_sched32 (dmap f d) = d_sched32 d. Proof. reflexivity. Qed.
Lemma d_alloc_n_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_alloc_n (dmap f d) = d_alloc_n d. Proof. reflexivity. Qed.
Lemma d_t_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_t (dmap f d) = d_t d. Proof. reflexivity. Qed.
Lemma sd_prog_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_prog (dmap f d) x = dmap f (sd_prog d x). Proof. reflexivity. Qed.
Lemma sd_pc_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_pc (dmap f d) x = dmap f (sd_pc d x). Proof. reflexivity. Qed.
Lemma sd_op_off_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_op_off (dmap f d) x = dmap f (sd_op_off d x). Proof. reflexivity. Qed.
Lemma sd_fe_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_fe (dmap f d) x = dmap f (sd_fe d x). Proof. reflexivity. Qed.
Lemma sd_cfg_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_cfg (dmap f d) x = dmap f (sd_cfg d x). Proof. reflexivity. Qed.
Lemma sd_repeats_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_repeats (dmap f d) x = dmap f (sd_repeats d x). Proof. reflexivity. Qed.
Lemma sd_terse_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_terse (dmap f d) x = dmap f (sd_terse d x). Proof. reflexivity. Qed.
Lemma sd_step_max_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_step_max (dmap f d) x = dmap f (sd_step_max d x). Proof. reflexivity. Qed.
Lemma sd_budget_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_budget (dmap f d) x = dmap f (sd_budget d x). Proof. reflexivity. Qed.
Lemma sd_steps_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_steps (dmap f d) x = dmap f (sd_steps d x). Proof. reflexivity. Qed.
Lemma sd_n_ok_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_ok (dmap f d) x = dmap f (sd_n_ok d x). Proof. reflexivity. Qed.
Lemma sd_n_liberr_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_liberr (dmap f d) x = dmap f (sd_n_liberr d x). Proof. reflexivity. Qed.
Lemma sd_n_skip_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_skip (dmap f d) x = dmap f (sd_n_skip d x). Proof. reflexivity. Qed.
Lemma sd_saw_liberr_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_saw_liberr (dmap f d) x = dmap f (sd_saw_liberr d x). Proof. reflexivity. Qed.
Lemma sd_last_rc_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_last_rc (dmap f d) x = dmap f (sd_last_rc d x). Proof. reflexivity. Qed.
Lemma sd_n_chk_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_chk (dmap f d) x = dmap f (sd_n_chk d x). Proof. reflexivity. Qed.
Lemma sd_n_fail_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_n_fail (dmap f d) x = dmap f (sd_n_fail d x). Proof. reflexivity. Qed.
Lemma sd_failed_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_failed (dmap f d) x = dmap f (sd_failed d x). Proof. reflexivity. Qed.
Lemma sd_alloc_base_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_alloc_base (dmap f d) x = dmap f (sd_alloc_base d x). Proof. reflexivity. Qed.
Lemma sd_out_bytes_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_out_bytes (dmap f d) x = dmap f (sd_out_bytes d x). Proof. reflexivity. Qed.
Lemma sd_out_written_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_out_written (dmap f d) x = dmap f (sd_out_written d x). Proof. reflexivity. Qed.
Lemma sd_digest_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_digest (dmap f d) x = dmap f (sd_digest d x). Proof. reflexivity. Qed.
Lemma sd_out_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_out (dmap f d) x = dmap f (sd_out d x). Proof. reflexivity. Qed.
Lemma sd_rng_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_rng (dmap f d) x = dmap f (sd_rng d x). Proof. reflexivity. Qed.
Lemma sd_live_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_live (dmap f d) x = dmap f (sd_live d x). Proof. reflexivity. Qed.
Lemma sd_arena_calls_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_arena_calls (dmap f d) x = dmap f (sd_arena_calls d x). Proof. reflexivity. Qed.
Lemma sd_h_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_h (dmap f d) x = dmap f (sd_h d x). Proof. reflexivity. Qed.
Lemma sd_bits_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_bits (dmap f d) x = dmap f (sd_bits d x). Proof. reflexivity. Qed.
Lemma sd_nbits_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_nbits (dmap f d) x = dmap f (sd_nbits d x). Proof. reflexivity. Qed.
Lemma sd_sched32_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_sched32 (dmap f d) x = dmap f (sd_sched32 d x). Proof. reflexivity. Qed.
Lemma sd_alloc_n_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_alloc_n (dmap f d) x = dmap f (sd_alloc_n d x). Proof. reflexivity. Qed.
Lemma sd_t_dmap {A B T H} (f : A -> B) (d : dstate A T H) x : sd_t (dmap f d) x = dmap f (sd_t d x). Proof. reflexivity. Qed.
#[export] Hint Rewrite @d_prog_dmap @d_pc_dmap @d_op_off_dmap @d_fe_dmap @d_cfg_dmap @d_repeats_dmap @d_terse_dmap @d_step_max_dmap @d_budget_dmap @d_steps_dmap @d_n_ok_dmap @d_n_liberr_dmap @d_n_skip_dmap @d_saw_liberr_dmap @d_last_rc_dmap @d_n_chk_dmap @d_n_fail_dmap @d_failed_dmap @d_alloc_base_dmap @d_out_bytes_dmap @d_out_written_dmap @d_digest_dmap @d_out_dmap @d_rng_dmap @d_live_dmap @d_arena_calls_dmap @d_h_dmap @d_bits_dmap @d_nbits_dmap @d_sched32_dmap @d_alloc_n_dmap @d_t_dmap : rdmap.
#[export] Hint Rewrite @sd_prog_dmap @sd_pc_dmap @sd_op_off_dmap @sd_fe_dmap @sd_cfg_dmap @sd_repeats_dmap @sd_terse_dmap @sd_step_max_dmap @sd_budget_dmap @sd_steps_dmap @sd_n_ok_dmap @sd_n_liberr_dmap @sd_n_skip_dmap @sd_saw_liberr_dmap @sd_last_rc_dmap @sd_n_chk_dmap @sd_n_fail_dmap @sd_failed_dmap @sd_alloc_base_dmap @sd_out_bytes_dmap @sd_out_written_dmap @sd_digest_dmap @sd_out_dmap @sd_rng_dmap @sd_live_dmap @sd_arena_calls_dmap @sd_h_dmap @sd_bits_dmap @sd_nbits_dmap @sd_sched32_dmap @sd_alloc_n_dmap @sd_t_dmap : rdmap.

Lemma d_arena_dmap {A B T H} (f : A -> B) (d : dstate A T H) : d_arena (dmap f d) = map (fun b => (f (fst b), snd b)) (d_arena d).
Proof. reflexivity. Qed.
Lemma d_blocks_dmap {A B T H} (f : A -> B) (d : dstate A T H) :
  d_blocks (dmap f d) = map (fun tb => (fst tb, (f (fst (snd tb)), snd (snd tb)))) (d_blocks d).
Proof. reflexivity. Qed.
#[export] Hint Rewrite @d_arena_dmap @d_blocks_dmap : rdmap.

(* ===================================================================== *)
(** ** The judgement *)
(* ===================================================================== *)
(** the request bound of the lockstep pass (            raised from RSimProg.REQMAX = 2^29-2^16 so that inflate's lazy window
    request 32 + (1 << wbits mod 2^32) passes with wbits unconstrained; PTotal.raw_malloc_STOT only needs n < 2^63 - 4097) *)
Definition REQMAXD : Z := 2^40.
Lemma REQMAX_le_D : REQMAX <= REQMAXD.  Proof. unfold REQMAX, REQMAXD. lia. Qed.

(** J3 (e): the library's request bound, ArmSpec.LIBREQ_MAX (not imported here; ZArmsFactsR.LIBREQ_D_eq ties the two) *)
Definition LIBREQ_D : Z := 8388640.

(** J3 (e) (the 10-30        RXcap       ;          's shape        and fit       ): THE CAPACITY LAWS, one record, passed
    explicitly. [RXcap X n]: a malloc pair of [n] over the held pairs [X] is within the second allocator's caps (OwnA r4's
    RXcap_A at the ASan instance). [CAP live A B E]: what a D-state's allocation fields allow (its live counter, its arena
    chain, the library's blocks) together with the caller's pairs [E]. [LROOM l c]: a library of [l] blocks has room for
    [c] more grants (the budget an arm's lockstep proof carries). All three are True at the U / P instance. *)
Record CapLaws {P1 P2 : Type} (RXcap : list (P1 * P2 * Z) -> Z -> Prop)
    (CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop)
    (LROOM : nat -> Z -> Prop) : Prop := mkCapLaws {
  (** the arena site: dsl.c's own two checks at a grant of [n] (dsl_zalloc's, verbatim: n <= DSL_BUF_MAX, live + header
      + n <= DSL_LIVE_MAX), at the zlib target's limits [Lz]; the grant keeps CAP; the release (arena := NULL; live := 0)
      keeps it *)
  cl_DH_arena : forall live A B E n, CAP live A B E -> (n <= DSL_BUF_MAX Lz)%N ->
    (Z.to_N live + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N -> RXcap (A ++ map snd B ++ E) (Z.of_N (DSL_ARENA_HDR Lz + n));
  cl_CAP_push : forall live A B E pq n, CAP live A B E -> (n <= DSL_BUF_MAX Lz)%N ->
    (Z.to_N live + (DSL_ARENA_HDR Lz + n) <= DSL_LIVE_MAX Lz)%N ->
    CAP (live + Z.of_N (DSL_ARENA_HDR Lz + n)) ((pq, Z.of_N (DSL_ARENA_HDR Lz + n)) :: A) B E;
  cl_CAP_release : forall live A B E, CAP live A B E -> CAP 0 [] B E;
  (** the library site (ZArmsFactsR's replay): a zlib grant of [req] bytes with room for one more block; the grant
      joins the library; a library that loses blocks keeps CAP *)
  cl_DH_lib : forall live A B E req, CAP live A B E -> LROOM (length B) 1 -> 1 <= req <= LIBREQ_D ->
    RXcap (A ++ map snd B ++ E) req;
  cl_CAP_lpush : forall live A B E b pq req, CAP live A B E -> LROOM (length B) 1 -> 1 <= req <= LIBREQ_D ->
    CAP live A ((b, (pq, req)) :: B) E;
  cl_CAP_sub : forall live A B B' E, incl (map snd B') (map snd B) -> (length B' <= length B)%nat ->
    CAP live A B E -> CAP live A B' E;
  (** the room: fewer grants, more blocks for one grant, fewer blocks *)
  cl_LROOM_mono : forall l c c', 0 <= c' <= c -> LROOM l c -> LROOM l c';
  cl_LROOM_push : forall l c, 0 <= c -> LROOM l (1 + c) -> LROOM (S l) c;
  cl_LROOM_rem : forall l l' c, (l' <= l)%nat -> LROOM l c -> LROOM l' c
}.
Arguments cl_DH_arena {P1 P2 RXcap CAP LROOM}.
Arguments cl_CAP_push {P1 P2 RXcap CAP LROOM}.
Arguments cl_CAP_release {P1 P2 RXcap CAP LROOM}.
Arguments cl_DH_lib {P1 P2 RXcap CAP LROOM}.
Arguments cl_CAP_lpush {P1 P2 RXcap CAP LROOM}.
Arguments cl_CAP_sub {P1 P2 RXcap CAP LROOM}.
Arguments cl_LROOM_mono {P1 P2 RXcap CAP LROOM}.
Arguments cl_LROOM_push {P1 P2 RXcap CAP LROOM}.
Arguments cl_LROOM_rem {P1 P2 RXcap CAP LROOM}.

(** J3 (e) (c), the value-fact route (                       ): every handle's zlib object satisfies the per-stream
    invariant OIdef.OI_D (a deflate state's legality and sizes; an inflate state's mode and window bits). The arm
    interface's one extra premise, given at every arm boundary by (d) from side 1's libinv, in the same conjunction as the
    library count; an arm reads it through want_def / want_inf's result *)
Definition OKH (hs : list (handle zobj)) : Prop :=
  Forall (fun e => match h_p e with Some o => OIdef.OI_D o | None => True end) hs.
(** J3 (e) (c) / (d): the library grants one arm may make, the room the arm interface field asks (          FIT       ,
    condition (ii): every arm cites this name; arm 12, def_copy = want_def + deflateCopy, is the largest at 10). The ASan
    instance shows LIB_CAP + ARM_ROOM <= LIBB once, with its CapLaws *)
Definition ARM_ROOM : Z := 10.

Section RSimD.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
(** the stdout lenses *)
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Hypothesis get_set1 : forall v s, get1 (set1 v s) = v.
Hypothesis set_set1 : forall v w s, set1 v (set1 w s) = set1 v s.
Hypothesis set_get1 : forall s, set1 (get1 s) s = s.
Hypothesis get_set2 : forall v s, get2 (set2 v s) = v.
Hypothesis set_set2 : forall v w s, set2 v (set2 w s) = set2 v s.
Hypothesis set_get2 : forall s, set2 (get2 s) s = s.
(** the allocators *)
Variables (malloc1 : Z -> Monad.M S1 (option P1)) (malloc2 : Z -> Monad.M S2 (option P2)).
Variables (free1 : P1 -> Monad.M S1 unit) (free2 : P2 -> Monad.M S2 unit).
(** the block-pair-indexed relation and its laws *)
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
(**            (set-15, patches 13x / 14x / 17x end the run on refusal): an exit in lockstep needs the two models running,
    with the same fd tables and file systems (Spec/RSimProg.exit_node_sim's [Rmodels], model invariants dropped) *)
Hypothesis HXmodels : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 ->
  m_halted mo1 = None /\ m_halted mo2 = None /\ m_fds mo1 = m_fds mo2 /\ m_fsys mo1 = m_fsys mo2.   (*         m_fsys (       sp1's FdNodes) *)

#[local] Abbreviation rsim := (rsim step1 step2 nexit nexit Phi1 Phi2).
#[local] Abbreviation rsimeq := (rsimeq step1 step2 Phi1 Phi2).

(** a malloc pair: never refused on either side (the global facts [Phi] make both allocators total), the pair joins [X] *)
Definition QM (X : list (P1 * P2 * Z)) (n : Z) (r1 : option P1) (r2 : option P2) : rel S1 S2 :=
  match r1, r2 with
  | Some p, Some q => RX ((p, q, n) :: X)
  | _, _ => fun _ _ _ _ => False
  end.
(** J3 (e): the capacity side of the allocators (the record [CapLaws] above): HM asks [RXcap], RW carries [CAP] *)
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> rsim (RX X) (malloc1 n) (malloc2 n) (QM X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, rsim (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

(* ------------------------------------------------------------------- *)
(** *** D-level: the paired witness *)
Section Generic.
Context {T H : Type}.
#[local] Abbreviation W := (dstate (P1 * P2) T H).
#[local] Abbreviation D1 := (dstate P1 T H).
#[local] Abbreviation D2 := (dstate P2 T H).
#[local] Abbreviation MD1 := (MD S1 P1 T H).
#[local] Abbreviation MD2 := (MD S2 P2 T H).
Implicit Types (w : W) (E : list (P1 * P2 * Z)).

(** the paired blocks a D-state holds: the arena chain, then the library's blocks *)
Definition wblocks w : list (P1 * P2 * Z) := d_arena w ++ map snd (d_blocks w).
(** J3 (e): the allocation fields CAP reads *)
Definition wfields w : Z * list (P1 * P2 * Z) * list (N * (P1 * P2 * Z)) := (d_live w, d_arena w, d_blocks w).
(** the relation at a D-level cut: the VM's pairs, then the caller's ([E]: cli.c's input buffer); J3 (e): and CAP *)
Definition RW E w : rel S1 S2 :=
  fun s1 mo1 s2 mo2 => RX (wblocks w ++ E) s1 mo1 s2 mo2 /\ CAP (d_live w) (d_arena w) (d_blocks w) E.
Lemma RW_fields E w w' s1 mo1 s2 mo2 : wfields w' = wfields w -> RW E w s1 mo1 s2 mo2 -> RW E w' s1 mo1 s2 mo2.
Proof.
  unfold wfields, RW, wblocks. intros HFe [HR HC]. injection HFe as E1 E2 E3. rewrite E1, E2, E3. split; assumption.
Qed.

Definition QW {A1 A2} E (QA : W -> A1 -> A2 -> Prop) : A1 * D1 -> A2 * D2 -> rel S1 S2 :=
  fun r1 r2 s1 mo1 s2 mo2 => exists w', QA w' (fst r1) (fst r2) /\ snd r1 = dmap fst w' /\ snd r2 = dmap snd w' /\ RW E w' s1 mo1 s2 mo2.
Definition eqA {A} : W -> A -> A -> Prop := fun _ a1 a2 => a1 = a2.

Definition RSDat {A1 A2} E w (m1 : MD1 A1) (m2 : MD2 A2) (QA : W -> A1 -> A2 -> Prop) : Prop :=
  rsim (RW E w) (m1 (dmap fst w)) (m2 (dmap snd w)) (QW E QA).
Definition RSDg {A1 A2} (m1 : MD1 A1) (m2 : MD2 A2) (QA : W -> A1 -> A2 -> Prop) : Prop := forall E w, RSDat E w m1 m2 QA.
Definition RSD {A} (m1 : MD1 A) (m2 : MD2 A) : Prop := RSDg m1 m2 eqA.

(* ------------------------------------------------------------------- *)
(** *** Structural rules *)
Lemma RSDat_post {A1 A2} E w (m1 : MD1 A1) (m2 : MD2 A2) (QA QA' : W -> A1 -> A2 -> Prop) :
  RSDat E w m1 m2 QA -> (forall w' a1 a2, QA w' a1 a2 -> QA' w' a1 a2) -> RSDat E w m1 m2 QA'.
Proof.
  intros Hm HQ. eapply rsim_post; [exact Hm|]. intros [a1 d1] [a2 d2] ? ? ? ? (w' & H1 & H2 & H3 & H4). exists w'. auto.
Qed.

(** [rsim] only looks at the two computations pointwise in the start state *)
Lemma rsim_extm {A B} (R : rel S1 S2) (m1 m1' : Monad.M S1 A) (m2 m2' : Monad.M S2 B) Q :
  (forall s, m1 s = m1' s) -> (forall s, m2 s = m2' s) -> rsim R m1' m2' Q -> rsim R m1 m2 Q.
Proof.
  intros E1 E2 [H12 H21]. split.
  - intros sa moa sb mob HR Ga Gb. rewrite E1, E2 in *. exact (H12 sa moa sb mob HR Ga Gb).
  - intros sb mob sa moa HR Gb Ga. rewrite E1, E2 in *. exact (H21 sb mob sa moa HR Gb Ga).
Qed.

Lemma RSDat_ret {A} E w (a : A) : RSDat E w (retD a) (retD a) eqA.
Proof. apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w. cbnp. splits; [reflexivity| reflexivity| reflexivity| exact HR]. Qed.
Lemma RSD_ret {A} (a : A) : RSD (retD a) (retD a).
Proof. intros E w. apply RSDat_ret. Qed.
Lemma RSD_ret' {A} (a : A) : RSD (ret a) (ret a).
Proof. intros E w. apply RSDat_ret. Qed.

Lemma RSDat_retg {A1 A2} E w (a1 : A1) (a2 : A2) (QA : W -> A1 -> A2 -> Prop) : QA w a1 a2 -> RSDat E w (retD a1) (retD a2) QA.
Proof. intros HQ. apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w. cbnp. splits; [exact HQ| reflexivity| reflexivity| exact HR]. Qed.

Lemma RSDat_unr {A1 A2} E w (QA : W -> A1 -> A2 -> Prop) : RSDat E w (unrD (A:=A1)) (unrD (A:=A2)) QA.
Proof. apply rsim_munr. Qed.
Lemma RSD_unr {A} : RSD (unrD (A:=A)) (unrD (A:=A)).
Proof. intros E w. apply RSDat_unr. Qed.

Lemma RSDat_bind {A1 A2 B1 B2} E w (m1 : MD1 A1) (m2 : MD2 A2) (k1 : A1 -> MD1 B1) (k2 : A2 -> MD2 B2) QA QB :
  RSDat E w m1 m2 QA -> (forall w' a1 a2, QA w' a1 a2 -> RSDat E w' (k1 a1) (k2 a2) QB) ->
  RSDat E w (bindD m1 k1) (bindD m2 k2) QB.
Proof.
  intros Hm Hk. unfold RSDat, bindD. eapply rsim_bind; [exact Hm|]. intros [a1 d1] [a2 d2]. unfold QW. cbnp.
  apply rsim_exI. intros w'. apply rsim_pure. intros HQ. apply rsim_pure. intros ->. apply rsim_pure. intros ->. exact (Hk _ _ _ HQ).
Qed.
Lemma RSD_bind {A B} (m1 : MD1 A) (m2 : MD2 A) (k1 : A -> MD1 B) (k2 : A -> MD2 B) :
  RSD m1 m2 -> (forall a, RSD (k1 a) (k2 a)) -> RSD (bindD m1 k1) (bindD m2 k2).
Proof. intros Hm Hk E w. eapply RSDat_bind; [apply Hm|]. intros w' a1 a2 <-. apply Hk. Qed.
(** the uniform chain step: an [eqA] first half, then the same continuation argument *)
Lemma RSDat_bind_eq {A B1 B2} E w (m1 : MD1 A) (m2 : MD2 A) (k1 : A -> MD1 B1) (k2 : A -> MD2 B2) QB :
  RSDat E w m1 m2 eqA -> (forall w' a, RSDat E w' (k1 a) (k2 a) QB) -> RSDat E w (bindD m1 k1) (bindD m2 k2) QB.
Proof. intros Hm Hk. eapply RSDat_bind; [exact Hm|]. intros w' a1 a2 <-. apply Hk. Qed.

(** reading the D-state: the continuations see the two projections of the witness *)
Lemma RSDat_getD_bind {B1 B2} E w (k1 : D1 -> MD1 B1) (k2 : D2 -> MD2 B2) QB :
  RSDat E w (k1 (dmap fst w)) (k2 (dmap snd w)) QB -> RSDat E w (bindD getD k1) (bindD getD k2) QB.
Proof.
  intros Hk. eapply (RSDat_bind E w getD getD k1 k2 (fun w' d1 d2 => w' = w /\ d1 = dmap fst w /\ d2 = dmap snd w)).
  - apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w. cbnp. splits; [reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| exact HR].
  - intros w' d1 d2 (-> & -> & ->). exact Hk.
Qed.

(* [comment removed for export]
 *)
Lemma RSDat_pureG {A} E w (m1 : MD1 A) (m2 : MD2 A) (mw : MD unit (P1 * P2) T H A) (r : A * W) :
  mw w tt = Ret (Ok (r, tt)) ->
  m1 (dmap fst w) = mret (fst r, dmap fst (snd r)) -> m2 (dmap snd w) = mret (fst r, dmap snd (snd r)) ->
  wfields (snd r) = wfields w ->
  RSDat E w m1 m2 eqA.
Proof.
  intros _ H1 H2 HB. unfold RSDat. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists (snd r). cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.

(** an action of the underlying program monads, related with [RW] kept *)
Lemma RSDat_liftP {A1 A2} E w (ma : Monad.M S1 A1) (mb : Monad.M S2 A2) (QA : W -> A1 -> A2 -> Prop) :
  rsim (RW E w) ma mb (fun a b s1 mo1 s2 mo2 => QA w a b /\ RW E w s1 mo1 s2 mo2) ->
  RSDat E w (liftP ma) (liftP mb) QA.
Proof.
  intros Hab. unfold RSDat, liftP. eapply rsim_bind; [exact Hab|]. intros a b. apply rsim_pure. intros HQ.
  apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w. cbnp. auto.
Qed.

Lemma RSDat_if {A1 A2} (b : bool) E w (m1 m1' : MD1 A1) (m2 m2' : MD2 A2) QA :
  (b = true -> RSDat E w m1 m2 QA) -> (b = false -> RSDat E w m1' m2' QA) ->
  RSDat E w (if b then m1 else m1') (if b then m2 else m2') QA.
Proof. intros H1 H2. destruct b; auto. Qed.


(** an INLINE setter composition / pure step (no branching on the state): the witness is read off the first equation after
    the projection laws put [F1 (dmap fst w)] in the form [dmap fst w'] *)
Lemma RSDat_modify_ext E w (F1 : D1 -> D1) (F2 : D2 -> D2) (w' : W) :
  F1 (dmap fst w) = dmap fst w' -> F2 (dmap snd w) = dmap snd w' -> wfields w' = wfields w ->
  RSDat E w (modifyD F1) (modifyD F2) eqA.
Proof.
  intros H1 H2 HB. unfold RSDat, modifyD. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.
Lemma RSDat_pure_ext {A} E w (f1 : D1 -> A * D1) (f2 : D2 -> A * D2) (a : A) (w' : W) :
  f1 (dmap fst w) = (a, dmap fst w') -> f2 (dmap snd w) = (a, dmap snd w') -> wfields w' = wfields w ->
  RSDat E w (pureD f1) (pureD f2) eqA.
Proof.
  intros H1 H2 HB. unfold RSDat, pureD. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.
Lemma RSDat_put_ext E w (d1 : D1) (d2 : D2) (w' : W) :
  d1 = dmap fst w' -> d2 = dmap snd w' -> wfields w' = wfields w -> RSDat E w (putD d1) (putD d2) eqA.
Proof.
  intros -> -> HB. unfold RSDat, putD. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.

(** J3 (e): a put that moves the allocation fields, given how [RW] goes across *)
Lemma RSDat_put_gen E w (d1 : D1) (d2 : D2) (w' : W) :
  d1 = dmap fst w' -> d2 = dmap snd w' -> (forall s1 mo1 s2 mo2, RW E w s1 mo1 s2 mo2 -> RW E w' s1 mo1 s2 mo2) ->
  RSDat E w (putD d1) (putD d2) eqA.
Proof.
  intros -> -> HT. unfold RSDat, putD. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity. exact (HT _ _ _ _ HR).
Qed.

(** the OPENED form of a pure step (after [unfold RSDat; cbv]; case analysis on the shared scrutinees already done) *)
Lemma RSDat_mret {A} E w (a : A) (w' : W) :
  wfields w' = wfields w -> rsim (RW E w) (mret (a, dmap fst w')) (mret (a, dmap snd w')) (QW E eqA).
Proof.
  intros HB. apply rsim_ret. intros s1 mo1 s2 mo2 HR. exists w'. cbnp. splits; try reflexivity. exact (RW_fields E w _ _ _ _ _ HB HR).
Qed.

(* ------------------------------------------------------------------- *)
(** *** J3 (e) (d): THE CONJUNCTION with side 1's own logic (                          writes it,           fits; FIT
            conjoined at the FRAME, with side 1's invariant threaded through the VM loop). A lockstep step whose side-1
    paths all end in a fact keeps that fact in its post: rsim relates side 1's paths to side 2's in both directions, so
    every result it relates is a side-1 path's result *)
Lemma rsim_conj1 {A B} (R : rel S1 S2) (m1 : Monad.M S1 A) (m2 : Monad.M S2 B) (Q : A -> B -> rel S1 S2)
    (P : A -> S1 -> Model -> Prop) :
  rsim R m1 m2 Q ->
  (forall s1 mo1 s2 mo2, R s1 mo1 s2 mo2 -> tglob step1 Phi1 (m1 s1) mo1 ->
     forall tr a s1' mo1', tpath step1 (m1 s1) mo1 tr (Ok (a, s1')) mo1' -> P a s1' mo1') ->
  rsim R m1 m2 (fun a b s1 mo1 s2 mo2 => Q a b s1 mo1 s2 mo2 /\ P a s1 mo1).
Proof.
  intros [H12 H21] HP. split.
  - intros s1 mo1 s2 mo2 HR G1 G2. destruct (H12 s1 mo1 s2 mo2 HR G1 G2) as [HPa HE]. split; [| exact HE].
    intros tr ra mo1' Hp. destruct (HPa tr ra mo1' Hp) as (rb & mo2' & Hpb & HRes). exists rb, mo2'. split; [exact Hpb|].
    destruct ra as [|[a s1']], rb as [|[b s2']]; cbn in HRes |- *; try contradiction; try exact I.
    split; [exact HRes| exact (HP s1 mo1 s2 mo2 HR G1 tr a s1' mo1' Hp)].
  - intros s2 mo2 s1 mo1 HR G2 G1. destruct (H21 s2 mo2 s1 mo1 HR G2 G1) as [HPb HE]. split; [| exact HE].
    intros tr rb mo2' Hp. destruct (HPb tr rb mo2' Hp) as (ra & mo1' & Hpa & HRes). exists ra, mo1'. split; [exact Hpa|].
    destruct rb as [|[b s2']], ra as [|[a s1']]; cbn in HRes |- *; try contradiction; try exact I.
    unfold RSim.flQ, RSim.fl in *. split; [exact HRes| exact (HP s1 mo1 s2 mo2 HR G1 tr a s1' mo1' Hpa)].
Qed.

(** side 1's paths of [m] from [d], [s] (under hsim's global facts) all end in [Q] *)
Definition PATHS1 {A} (m : MD1 A) (d : D1) (s : S1) (mo : Model) (Q : A -> D1 -> S1 -> Model -> Prop) : Prop :=
  tglob step1 Phi1 (m d s) mo -> forall tr a d' s' mo', tpath step1 (m d s) mo tr (Ok ((a, d'), s')) mo' -> Q a d' s' mo'.

(** ... at the D level: a fact of side 1's result and D-state *)
Lemma RSDat_conj1 {A1 A2} E w (m1 : MD1 A1) (m2 : MD2 A2) (QA : W -> A1 -> A2 -> Prop) (I : A1 -> D1 -> Prop) :
  RSDat E w m1 m2 QA ->
  (forall s1 mo1 s2 mo2, RW E w s1 mo1 s2 mo2 -> PATHS1 m1 (dmap fst w) s1 mo1 (fun a d' _ _ => I a d')) ->
  RSDat E w m1 m2 (fun w' a1 a2 => QA w' a1 a2 /\ I a1 (dmap fst w')).
Proof.
  intros Hm HI. unfold RSDat in *.
  eapply rsim_post; [apply (rsim_conj1 _ _ _ _ (fun r s1 mo1 => I (fst r) (snd r)) Hm)|].
  - intros s1 mo1 s2 mo2 HR G1 tr [a d1'] s1' mo1' Hp. exact (HI s1 mo1 s2 mo2 HR G1 tr a d1' s1' mo1' Hp).
  - intros [a1 d1] [a2 d2] s1 mo1 s2 mo2 [(w' & HQ & H1 & H2 & HRW) HIa]. exists w'. cbn [Datatypes.fst Datatypes.snd] in *.
    subst d1. splits; [exact HQ| exact HIa| reflexivity| exact H2| exact HRW].
Qed.

(** THE JUDGEMENT WITH A SIDE-1 INVARIANT [I] at the start (side 1's D-state and machine state): the VM loop's layers *)
Definition RSDatI {A1 A2} (I : D1 -> S1 -> Model -> Prop) E w (m1 : MD1 A1) (m2 : MD2 A2) (QA : W -> A1 -> A2 -> Prop) : Prop :=
  rsim (fun s1 mo1 s2 mo2 => RW E w s1 mo1 s2 mo2 /\ I (dmap fst w) s1 mo1) (m1 (dmap fst w)) (m2 (dmap snd w)) (QW E QA).
Lemma RSDatI_of {A1 A2} I E w (m1 : MD1 A1) (m2 : MD2 A2) QA : RSDat E w m1 m2 QA -> RSDatI I E w m1 m2 QA.
Proof. intros Hm. unfold RSDatI. eapply rsim_pre; [exact Hm|]. intros s1 mo1 s2 mo2 [HR _]. exact HR. Qed.
Lemma RSDatI_weaken {A1 A2} (I I' : D1 -> S1 -> Model -> Prop) E w (m1 : MD1 A1) (m2 : MD2 A2) QA :
  (forall d s mo, I d s mo -> I' d s mo) -> RSDatI I' E w m1 m2 QA -> RSDatI I E w m1 m2 QA.
Proof. intros HI Hm. unfold RSDatI in *. eapply rsim_pre; [exact Hm|]. intros s1 mo1 s2 mo2 [HR HJ]. exact (conj HR (HI _ _ _ HJ)). Qed.
Lemma RSDatI_getD_bind {B1 B2} I E w (k1 : D1 -> MD1 B1) (k2 : D2 -> MD2 B2) QB :
  RSDatI I E w (k1 (dmap fst w)) (k2 (dmap snd w)) QB -> RSDatI I E w (bindD getD k1) (bindD getD k2) QB.
Proof.
  intros Hk. unfold RSDatI in *.
  apply (rsim_extm _ _ (k1 (dmap fst w) (dmap fst w)) _ (k2 (dmap snd w) (dmap snd w))); [intros s; reflexivity| intros s; reflexivity| exact Hk].
Qed.
(** a pure fact the invariant gives may be used before the step *)
Lemma RSDatI_pure {A1 A2} I E w (m1 : MD1 A1) (m2 : MD2 A2) QA (P : Prop) :
  (forall s1 mo1, I (dmap fst w) s1 mo1 -> P) -> (P -> RSDatI I E w m1 m2 QA) -> RSDatI I E w m1 m2 QA.
Proof.
  intros HP Hm. unfold RSDatI in *. apply rsim_pointwise. intros s1 mo1 s2 mo2 [HR HI].
  eapply rsim_pre; [exact (Hm (HP s1 mo1 HI))|]. intros s1' mo1' s2' mo2' (-> & -> & -> & ->). exact (conj HR HI).
Qed.
(** THE BIND THAT CONJOINS: the first step's side-1 paths carry the invariant over to its continuation *)
Lemma RSDatI_bind_conj {A1 A2 B1 B2} (I : D1 -> S1 -> Model -> Prop) (I' : D1 -> S1 -> Model -> Prop) E w
    (m1 : MD1 A1) (m2 : MD2 A2) (k1 : A1 -> MD1 B1) (k2 : A2 -> MD2 B2) QA QB :
  RSDatI I E w m1 m2 QA ->
  (forall s1 mo1, I (dmap fst w) s1 mo1 -> PATHS1 m1 (dmap fst w) s1 mo1 (fun _ d' s' mo' => I' d' s' mo')) ->
  (forall w' a1 a2, QA w' a1 a2 -> RSDatI I' E w' (k1 a1) (k2 a2) QB) ->
  RSDatI I E w (bindD m1 k1) (bindD m2 k2) QB.
Proof.
  intros Hm HP Hk. unfold RSDatI, bindD.
  eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 => QW E QA r1 r2 s1 mo1 s2 mo2 /\ I' (snd r1) s1 mo1).
  - apply (rsim_conj1 _ _ _ _ (fun r s mo => I' (snd r) s mo) Hm).
    intros s1 mo1 s2 mo2 [_ HI] G1 tr [a d'] s' mo' Hp. exact (HP s1 mo1 HI G1 tr a d' s' mo' Hp).
  - intros [a1 d1] [a2 d2].
    eapply rsim_pre with (R := fun s1 mo1 s2 mo2 => exists w',
        (QA w' a1 a2 /\ d1 = dmap fst w' /\ d2 = dmap snd w') /\ (RW E w' s1 mo1 s2 mo2 /\ I' (dmap fst w') s1 mo1)).
    + apply rsim_exI. intros w'. apply rsim_pure. intros (HQ & -> & ->). exact (Hk w' a1 a2 HQ).
    + intros s1 mo1 s2 mo2 [(w' & HQ & H1 & H2 & HR) HI]. cbn [Datatypes.fst Datatypes.snd] in H1. cbn [Datatypes.fst Datatypes.snd] in H2. cbn [Datatypes.fst Datatypes.snd] in HI. cbn [Datatypes.fst Datatypes.snd] in HQ.
      exists w'. subst d1 d2. split; [split; [exact HQ| split; reflexivity]| exact (conj HR HI)].
Qed.
(** the plain bind: the continuation needs no invariant *)
Lemma RSDatI_bind_drop {A1 A2 B1 B2} (I : D1 -> S1 -> Model -> Prop) E w
    (m1 : MD1 A1) (m2 : MD2 A2) (k1 : A1 -> MD1 B1) (k2 : A2 -> MD2 B2) QA QB :
  RSDatI I E w m1 m2 QA -> (forall w' a1 a2, QA w' a1 a2 -> RSDat E w' (k1 a1) (k2 a2) QB) ->
  RSDatI I E w (bindD m1 k1) (bindD m2 k2) QB.
Proof.
  intros Hm Hk. eapply (RSDatI_bind_conj I (fun _ _ _ => True)); [exact Hm| intros s1 mo1 _ _ tr a d' s' mo' _; exact Logic.I|].
  intros w' a1 a2 HQ. apply RSDatI_of. exact (Hk w' a1 a2 HQ).
Qed.

(** a pure step / a setter composition that keeps a fact [P] of the witness (rpure's / RSDat_modify_ext's, with [P]) *)
Lemma RSDat_pureG_P {A} E w (m1 : MD1 A) (m2 : MD2 A) (mw : MD unit (P1 * P2) T H A) (r : A * W) (P : W -> Prop) :
  mw w tt = Ret (Ok (r, tt)) ->
  m1 (dmap fst w) = mret (fst r, dmap fst (snd r)) -> m2 (dmap snd w) = mret (fst r, dmap snd (snd r)) ->
  wfields (snd r) = wfields w -> P (snd r) ->
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ P w').
Proof.
  intros _ H1 H2 HB HP. unfold RSDat. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists (snd r). cbnp. splits; try reflexivity; [exact HP| exact (RW_fields E w _ _ _ _ _ HB HR)].
Qed.
Lemma RSDat_modify_P E w (F1 : D1 -> D1) (F2 : D2 -> D2) (w' : W) (P : W -> Prop) :
  F1 (dmap fst w) = dmap fst w' -> F2 (dmap snd w) = dmap snd w' -> wfields w' = wfields w -> P w' ->
  RSDat E w (modifyD F1) (modifyD F2) (fun w'' a1 a2 => a1 = a2 /\ P w'').
Proof.
  intros H1 H2 HB HP. unfold RSDat, modifyD. rewrite H1, H2. apply rsim_ret. intros s1 mo1 s2 mo2 HR.
  exists w'. cbnp. splits; try reflexivity; [exact HP| exact (RW_fields E w _ _ _ _ _ HB HR)].
Qed.

(** the witness after an arena grant *)
Definition wpush (p : P1) (q : P2) (total : Z) w : W :=
  sd_arena_calls (sd_live (sd_arena w ((p, q, total) :: d_arena w)) (d_live w + total)) (N.succ (d_arena_calls w)).
End Generic.

(* [comment removed for export] *)
Ltac rhead t := lazymatch t with ?f _ => rhead f | _ => t end.
Ltac rp_case := idtac; lazymatch goal with |- context [match ?x with _ => _ end] => destruct x end.
Ltac rp_side := cbv beta zeta delta [pureD modifyD modify mret ret retD]; autorewrite with rdmap; repeat (progress rp_case); reflexivity.
Ltac rb_side := unfold wfields; cbnp; repeat (progress rp_case); cbnp; autorewrite with rdmap; reflexivity.
Ltac rpure mw := let h := rhead mw in unfold h; eapply (RSDat_pureG _ _ _ _ mw); [reflexivity| rp_side| rp_side| rb_side].
Ltac rext_side := cbv beta zeta delta [modify]; autorewrite with rdmap; reflexivity.
Ltac ropen := unfold RSDat; cbv beta zeta delta [pureD modifyD modify putD ret retD]; autorewrite with rdmap;
              repeat (progress rp_case); apply RSDat_mret; rb_side.
Ltac rmodify := ropen.
Ltac rpurex := ropen.
(* ------------------------------------------------------------------- *)
(** *** DslPrimD: cursor, filler, schedule, handles (pure atoms) *)
Lemma fr_avail_R {T H : Type} : RSD (@fr_avail S1 P1 T H) (@fr_avail S2 P2 T H).
Proof. intros E w. rpure (@fr_avail unit (P1 * P2) T H). Qed.
Lemma get_cfg_R {T H : Type} : RSD (@get_cfg S1 P1 T H) (@get_cfg S2 P2 T H).
Proof. intros E w. rpure (@get_cfg unit (P1 * P2) T H). Qed.
Lemma dsl_u8_R {T H : Type} : RSD (@dsl_u8 S1 P1 T H) (@dsl_u8 S2 P2 T H).
Proof. ltac2:(KReplay.run1z_chk (kr_t_RSimD ()) [] "##ivp%1p%2p'2p200p201g0000S10g000PS11Q11p,2P!s'$2O2S12g0010S13O2S14O1S15g001NS16Q12f2f1O3g002_f3f2Q13f1f0g0048S17p,2S!su%!sC&Q16!s5+O3S18g005HS19Q11!sE/5f4O3S1:O2S1;g005hS1<g006ES1=!sI%4f3f0O4g007RS1>!s;0S1?O2g008_S1@!s~/4f3O3S1Ag009?S1Bf0O4Q!sI&!s;$]S1Cg00:gS1D!sy0Q!sy&<6S1E!s@-g00=DS1FQ1?g00=aS1Gg00>?S1HO1O2O5O4n010!s#$20000i201dpB0120S1IO6Q!vE%2!w7$!vE12!vE'JQ!v@22!v@'KO2S1LQ1<Q!v6%2!t~,>!s60S1MO2Q!v+/2!v+'NQ!v#1NQ1CQ!uu%!su-!se$E!s;-Q1FQ1MQ1GQ!ua;!u\'OO6g00>dS1Pg00@5S1QQ1!uS%4!uP/Q1!tb+RO2!uK%!sO&!u9%SQ1>!s70TO2S1U!uM+!s|'3S1V!uK2V!uK%!sd0WQ1T!uL$!s<+!uJ$T!uJ?S1Xg00@US1Yg00@og00B:S1Zg00CDS1[!uC$!uF%VO2S1\Q1QO2S1]O1S1^!yY$DQS1_Q1ZQ1^g00E\S1`Q1]!tw$\Q1QQ!t0$FiO4O2O3!sX$GIS1aQ!|<$GgS1bQ12!|U+g00I3S1cp!}l0d!uL4>!sX+Q!sg1Q1df0O6S1eO4S1f!us,S1gO5O6!tF%IPS1hg00IjS1i!~6$!u]'AO!t@$j!s;&!uP%!u~%;!s:$O2S1kO1S1lQ1`Q1k!u`$!sA%!{>31f6f5O3S1mO2S1n!{>,!~q$!u//!s5$df2O6S1o!{U+!s>&oO4S1p!{V,:Q1B!s<&q!s:-!{L'!s\/rQ1pO2S1sf1!xi3f0!wY%i211s!{B$1!uj0!uU7!t:+c!z`,!}q&t!{a3!uq&uO2S1v!{d,5f4f2O4S1w!{d&!s7+xO2S1y!t3'tQ1B!s>%z!s9-!{['!s[&Q1x!{X+!s9$!y2$x!{X/S1{O4S1|!{^3}O3S1~!wJ5g00K0S20!t@'}O3S21O6O4!vO'!vJ%S2!s1'0Q1a!sT$S!s+$hQ!yS2!y>:nQ1<f1!wf$Q!x60s!tc5!uY4p!~306!xJ21!ty1Q2!xU$21z!s6$2!t~'T!t~TQ1wf1O2S23Q!z93rf1O2!u0Df1!wb024!u240!u26!u,-0Q13O1Q1W!s1,!u7Ny!u,2f1!yX$S25!u07{!tkHi231l!s6$3Q1U!t8$9!tc$!#3^&;O2!#3S5n!#3S&26O1S27Q1`Q26!tk$n!#3S97f6O3O2f!}?+m!~g$!u/,6f5Q1df3O6!#8x+m!|C,6f5f3O4!}-&!s4&S28O2S29!sn5!x%&!sN$Q1FQ28!x&1:!z6C!ul/!uW8!tp+!#3U$u!#3I2!ug4uQ1B!u9%!s6'29Q2:!#:t32;O3S2<!uJ6!~7&uQ!sI%=!~75O3f0Q1Y!ykG!#5e1tQ1zO3S2>!yc6!#3W+!sI$?!tF62!tD\|O3S2@!tD@!sI$A!tD7i241bn0112401020101pB2124!#9E'3f2Q1eO4g00KMS2B!#<]5O6Q1fg00L`S2C!sF:=!st4N1S2D!sT:E!sT/Q1gO5g00OBS2E!sW4Q1gO7O6!}'0!y\%!{A$FO2Q!#I37IQ1eO7g00PTS2G!s_%2F!w#'8!w#'VQ1XO3S2H!#?P4!w#'!sI'IO6O4O3O3eQ1aQ1J!sX,!#G2$20!sd$p!#@f%2J!#@f82!#@f0!sb&Jf0O6S2KO4S2L!#@f,2M!#@f$J!uw,2!uw'NO!t6$N!s;&!#4/-L!s:$O2S2OO1S2P!}V$O!ut$!sA%!#Ht4!#=i$2QO2S2R!#Ht-!#@\/!s5%2Jf2O6S2S!#I3,!s>$SO4S2T!#@\+KQ1B!s<&U!s:-!#I&+!s\,VQ2TO2S2W!#@\<!#4$+!ue'!uP8!t5+~!u-5Q!#>,8X!#>,:!v|1!vg:!vN$f1!u7$Q!u_/2W!tP6!#>,12T!#>,PX!#;y/!#>$,!tyK23Q!wS22V!#=v0!vK,!#=YEX!#=YD!vcLy!v\15!v\7{!taM!#=J62Q1L!#=J$!|A12R!|A+YO1S2Z!ts$YQ1@!sA'!|A5!#:a22Q!#=J/!|b$Q2J!#=J/2QQ!#<~-!sJ'Q!#<`H!vb+!tm7!t-+<!t-7!#;T=!wfF!wZ+>!y=7!#;8;!t$O@!t$7!#:t7!#:o=!#6M%KO4Q!#:j'!#6a-O6Q2LQ!#:e'!sA2!#5I&!sj,D!sO:E!sO/Q2MO5Q!#:['!sR,Q2M!#:[0!#7b'JO2S2[!#:['!s^-13Q1OQ2KO7Q!#:V$2Q2[!vE'JQ!#:H-!t7'Q!#::/!{Y/!#;s'5O2S2\!}K$1g00Q]Q14O2O1S2]O2S2^!y_$\Q2]!t8'5g00R;S2_!#4[%!#?U,9Q1vf0Q1zQ!#N82O3S2`O4g00SJS2a!sa+`O4!s<$TZS2b!s<1!tG5Q!tB+f2O4Q!sm+f2!sV$!sg+!s6%!{&+^!sp<4f3f1!sp+!s4&!sp+!s6+S2cO2S2dQ1h!stB!v&'R!sB'RQ1B!sk$3S2e!t8/Q2e!t91!s7+cO3eQ!t;[!#Ik&!uP'!#Ik$!s4&S2f!#S>'!s9$Q1FQ2f!#[p0O3S2g!tx1g!tx3g!tx,!}$9!u1@!zY$I!t1+!s5'!t1+!s7-!si>f0!sh/!~g$!sg-!s6%!{\$hQ2^g00UkS2h!t&'3Q!s2%f0!|%$O=g00W@!|t+3f1f0Q1Pp!#Dl/O4!s9&!|q,!zz$XS!s_&O3O9ei251wpB0125i261E!s1$6g00Yd!s|%3!t#11!u?$!t#0!#8,$5ei271H!sf$7i281T!s1$8o").
Qed.
Lemma dsl_rand_R {T H : Type} : RSD (@dsl_rand S1 P1 T H) (@dsl_rand S2 P2 T H).
Proof. intros E w. rpure (@dsl_rand unit (P1 * P2) T H). Qed.
Lemma dsl_fill_R {T H : Type} n : RSD (@dsl_fill S1 P1 T H n) (@dsl_fill S2 P2 T H n).
Proof. intros E w. rpure (@dsl_fill unit (P1 * P2) T H n). Qed.
Lemma aef_alloc_deny_R {T H : Type} : RSD (@aef_alloc_deny S1 P1 T H) (@aef_alloc_deny S2 P2 T H).
Proof. ltac2:(KReplay.run1z_chk (kr_t_RSimD ()) [] "##Uop%1p%2p'2p200p201g0000S10g000PS11Q11p,2P!s'$2O2S12g0010S13O2S14O1S15g001NS16Q12f2f1O3g002_f3f2g005HS17f1f0g0048S18p,2S!sz%f3f2Q17Q16!s5+O3S19g008_S1:!sB/4f3O3S1;g00[5S1<g00\JS1=!sD+f0O4g00]\S1>g00_3S1?!sC0O1g00`AS1@!s=0S1A!u#$aSS1B!s@-g00bfS1Cg00=DS1DQ1Ag00=aS1Eg00>?S1FO1O2O1O5O4i201dpB0120S1GO6Q!u]%2!vT$!u]12!u]'HQ!uX/2!uX'IQ1<Q!uN%2!tr'Q1>Q!uD%!s9+O1Q!u?%!s8+S1JO3Q!u:%!s;&Q1CQ1DQ1JQ1EQ!t~/!ty'KO6g00d7S1Lg00@5S1MQ1!tp%4Q1@!s2&!t+%NQ13!u%+Q1!u#+O!u#%!s8&f1O4S1P!u$%!s:-O1S1Qf0!tp$!s=+!tn%f0!tm3i211ipB2121S1Rg00@US1Sg00@og00B:S1Tg00CDS1UQ!za$!tc,!v{&VO2S1WQ1MO2S1XO1S1YO2g00DQS1ZQ1TQ1Yg00E\S1[Q1X!uM$WQ1MQ!t<$FiO4O2O3!sX$GIS1\Q!zS$GgS1]Q12!zl+g00I3S1^p!|00_!uY&!vX$!wI'@!s[+Q!sj1Q1_f0O6S1`O4S1a!v%/S1bO5O6!tK%IPS1cg00IjS1d!|R$!un';O2S1eO2S1f!s>&!uX%!v:0!t>%5f4O3S1gO2S1h!sS$O2S1iO1S1jQ1[Q1i!v%$!sA%!x['g!zP,!sh$!u7/!s5$_f2O6S1kO4S1l!zj,!sD&k!xk%m!uz+!s<+!y/$!{3$2O3i221s!zV$2!u<0!tf@^!xg,!uQ&n!sD'n!zU,5f4f2O4S1o!zU,!s:&!|U$!sJ0p!za+!s9$!x-'p!zb1S1qO4S1rO3S1s!v/5g00K0S1t!tX'!sN$uO6!ue,!u`%S1v!s1&0Q1\!|o$!|u%cQ!x;2!weClQ1mf1O3!tZ5!uD5f1!uC3w!ti5Q1vO3i231z!s6$3!tn'=!~s0x!t|Wf1Q1mQ!w0%!t|5qO6S1y!t]8!tX-0Q13O1!x;&!t]+z!s?,!v`ToQ1>f1O1!tg$S1{Q!tS:i241l!s6$4Q1SQ!}C29O2S1|O2S1}!}C6e!}&+~O1!t^$~!tS$e!t^0;!{?'O!s8'!#6b$PQ1Q!zm&!#6h&2!#6P7Q2!#6Q3S21O3S2!#4+/4f3!w8$!ze%OQ!sI%3!xz5O2!~1+3f2Q1`O4g00ePS24!#4y5O6!#34'!sT-fbS25!sT:ag00h8S26!sF:B!st/Q1bO5g00iNS27!sW4Q1bO7O6!xn$}Q!#?T7GQ1`O7g00PTS2!sG%Q1|!w1'9!wC'VQ1RO3S29!#7W4!vQ'!sI':O6O4O3O3e!zZ$H!sX,!#>;%t!sd$p!#8p%2;!#8p;2!#8p0!s5%2;f0O6S2<O4S2=!#8p/2>!#8p$H!ug$!zI$2!zI'IO2S2?O2S2@!s>&!#8f9!#6;&2AO2S2B!sS$O2S2CO1S2DQ1[Q2CQ1:Q!sA&!vH&2A!#@8-!#8f/!s5%2;f2O6S2EO4S2F!#@R-!sD$EO4O1S2G!up+!s<+!#8f/!#8a+!u7'!taAs!tU5Q!#6y72H!#6y:!vN1!uxC2FQ2G!#6y0!tG,!#6W6!tG+!#6R'x!tGWf1Q2G!#6D1!tG,qO6S2I!tJC!#6'&!#66/!tTO{Q!t3?!#5w,!zT+HO2S2JO2S2K!zT52?!z;+L!#5w$2L!tG$?!tG/1IQ!#4w-2f4f3Q2;Q!#4i?!|Y&<O4Q!#4d'!|m/!#4d'!sO/5!sO92=Q!#4Z'!sj3B!sj/Q2>O5Q!#4U'!sR,Q2>!#4U&2K!#JL8KQ2<O7Q!#4P$2Q2J!ut'HQ!#4B-!sz'Q!#44/S!~B'3Q15O2S2M!xP$1g00Q]Q14!#3C$NO2S2O!w#$MQ2N!t/$3Q15g00R;S2P!#<J,g00SJS2Q!s9-!s;$TZS2R!s;0S2SO2!uO$!t$6Q!s{+!#5Y6N!#?~12TO4Q!tB+Q2TO4O4Q!t>+!s7+S!uj$!t@E!#7\':!s/'<!}3$>Q1zO1Q1NO3!sz%3S2U!tI1U!tI3U!tI3g00UkS2V!sE%:O3Q!s2%f0!wZ$O=g00W@!xM+7f1f0Q1Lp!#:?/O4!s9&!xJ,!w,$XS!s_&O3O9ei251w!{F$5i261E!s1$6g00Yd!s|%7!t#11f0!t#3!s9$O5ei271H!sf$7i281T!s1$8o").
Qed.
Lemma aef_alloc_count_R {T H : Type} : RSD (@aef_alloc_count S1 P1 T H) (@aef_alloc_count S2 P2 T H).
Proof. intros E w. rpure (@aef_alloc_count unit (P1 * P2) T H). Qed.
Lemma tget_R {T H : Type} : RSD (@tget S1 P1 T H) (@tget S2 P2 T H).
Proof. intros E w. rpure (@tget unit (P1 * P2) T H). Qed.
Lemma tput_R {T H : Type} t : RSD (@tput S1 P1 T H t) (@tput S2 P2 T H t).
Proof. intros E w. rpure (@tput unit (P1 * P2) T H t). Qed.
Lemma get_handles_R {T H : Type} : RSD (@get_handles S1 P1 T H) (@get_handles S2 P2 T H).
Proof. intros E w. rpure (@get_handles unit (P1 * P2) T H). Qed.
Lemma handle_at_R {T H : Type} i : RSD (@handle_at S1 P1 T H i) (@handle_at S2 P2 T H i).
Proof. intros E w. rpure (@handle_at unit (P1 * P2) T H i). Qed.
Lemma dsl_hset_R {T H : Type} kind is_old newp n : RSD (@dsl_hset S1 P1 T H kind is_old newp n) (@dsl_hset S2 P2 T H kind is_old newp n).
Proof. intros E w. rpure (@dsl_hset unit (P1 * P2) T H kind is_old newp n). Qed.
Lemma get_live_R {T H : Type} : RSD (@get_live S1 P1 T H) (@get_live S2 P2 T H).
Proof. intros E w. rpure (@get_live unit (P1 * P2) T H). Qed.
Lemma dsl_fold_R {T H : Type} bs : RSD (@dsl_fold S1 P1 T H bs) (@dsl_fold S2 P2 T H bs).
Proof. intros E w. rpure (@dsl_fold unit (P1 * P2) T H bs). Qed.

(** the chain tactic: binds, state reads, branches on shared values, atoms by head symbol *)
Ltac ratom_prim :=
  idtac;
  lazymatch goal with
  | |- RSDat _ _ (@fr_avail _ _ _ _) _ _ => apply fr_avail_R
  | |- RSDat _ _ (@get_cfg _ _ _ _) _ _ => apply get_cfg_R
  | |- RSDat _ _ (@dsl_u8 _ _ _ _) _ _ => apply dsl_u8_R
  | |- RSDat _ _ (@dsl_rand _ _ _ _) _ _ => apply dsl_rand_R
  | |- RSDat _ _ (@dsl_fill _ _ _ _ _) _ _ => apply dsl_fill_R
  | |- RSDat _ _ (@aef_alloc_deny _ _ _ _) _ _ => apply aef_alloc_deny_R
  | |- RSDat _ _ (@aef_alloc_count _ _ _ _) _ _ => apply aef_alloc_count_R
  | |- RSDat _ _ (@tget _ _ _ _) _ _ => apply tget_R
  | |- RSDat _ _ (@tput _ _ _ _ _) _ _ => apply tput_R
  | |- RSDat _ _ (@get_handles _ _ _ _) _ _ => apply get_handles_R
  | |- RSDat _ _ (@handle_at _ _ _ _ _) _ _ => apply handle_at_R
  | |- RSDat _ _ (@dsl_hset _ _ _ _ _ _ _ _) _ _ => apply dsl_hset_R
  | |- RSDat _ _ (@get_live _ _ _ _) _ _ => apply get_live_R
  | |- RSDat _ _ (@dsl_fold _ _ _ _ _) _ _ => apply dsl_fold_R
  | |- RSDat _ _ (ret _) (ret _) _ => apply RSDat_ret
  | |- RSDat _ _ (retD _) (retD _) _ => apply RSDat_ret
  | |- RSDat _ _ unrD unrD _ => apply RSDat_unr
  | |- RSDat _ _ (modify _) (modify _) _ => rmodify
  | |- RSDat _ _ (modifyD _) (modifyD _) _ => rmodify
  | |- RSDat _ _ (pureD _) (pureD _) _ => rpurex
  | |- RSDat _ _ (putD _) (putD _) _ => eapply RSDat_put_ext; [rext_side| rext_side| rb_side]
  end.
(*                        (               , P2 base speed;          's lead; proof-only): the chain's rdmap rewrite only
   when the goal holds a dmap. Every rdmap lemma's left side is a projection or a setter OF a dmap (l.112-120, 736), so
   on a goal without one the rewrite does nothing, but it walked the whole goal 68 times at every chain step
   (vop_checkD_R: 130 calls, 97.7% of its 36.6 s) *)
Ltac rdmap_if := lazymatch goal with |- context [dmap _ _] => autorewrite with rdmap | |- _ => idtac end.
Ltac rchain_with atom :=
  cbv beta; rdmap_if;
  lazymatch goal with
  | |- RSDat _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; rchain_with atom
  | |- RSDat _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; rchain_with atom
  | |- RSDat _ _ (bindD _ _) (bindD _ _) _ => eapply RSDat_bind_eq; [rchain_with atom| intros ? ?; rchain_with atom]
  | |- RSDat _ _ (bind _ _) (bind _ _) _ => eapply RSDat_bind_eq; [rchain_with atom| intros ? ?; rchain_with atom]
  | |- RSDat _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; rchain_with atom
  | |- RSDat _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => destruct x; rchain_with atom
  | |- _ => atom
  end.
Ltac rsolve_with atom := intros ?E0 ?w0; rchain_with atom.

Lemma dsl_u16_R {T H : Type} : RSD (@dsl_u16 S1 P1 T H) (@dsl_u16 S2 P2 T H).
Proof. unfold dsl_u16. rsolve_with ratom_prim. Qed.
Ltac ratom2 := idtac; lazymatch goal with |- RSDat _ _ (@dsl_u16 _ _ _ _) _ _ => apply dsl_u16_R | |- _ => ratom_prim end.
Lemma dsl_u32_R {T H : Type} : RSD (@dsl_u32 S1 P1 T H) (@dsl_u32 S2 P2 T H).
Proof. unfold dsl_u32. rsolve_with ratom2. Qed.
Ltac ratom3 := idtac; lazymatch goal with |- RSDat _ _ (@dsl_u32 _ _ _ _) _ _ => apply dsl_u32_R | |- _ => ratom2 end.
Lemma dsl_u64_R {T H : Type} : RSD (@dsl_u64 S1 P1 T H) (@dsl_u64 S2 P2 T H).
Proof. unfold dsl_u64. rsolve_with ratom3. Qed.
Lemma dsl_flag_R {T H : Type} : RSD (@dsl_flag S1 P1 T H) (@dsl_flag S2 P2 T H).
Proof. unfold dsl_flag. rsolve_with ratom_prim. Qed.
Lemma dsl_choice_R {T H : Type} n : RSD (@dsl_choice S1 P1 T H n) (@dsl_choice S2 P2 T H n).
Proof. unfold dsl_choice. rsolve_with ratom_prim. Qed.
Lemma dsl_bounded_R {T H : Type} L cap : RSD (@dsl_bounded S1 P1 T H L cap) (@dsl_bounded S2 P2 T H L cap).
Proof. unfold dsl_bounded. rsolve_with ratom2. Qed.
Ltac ratom4 := idtac; lazymatch goal with
  | |- RSDat _ _ (@dsl_bounded _ _ _ _ _ _) _ _ => apply dsl_bounded_R
  | |- RSDat _ _ (@dsl_choice _ _ _ _ _) _ _ => apply dsl_choice_R
  | |- RSDat _ _ (@dsl_flag _ _ _ _) _ _ => apply dsl_flag_R
  | |- RSDat _ _ (@dsl_u64 _ _ _ _) _ _ => apply dsl_u64_R
  | |- _ => ratom3 end.
Lemma dsl_take_R {T H : Type} L cap : RSD (@dsl_take S1 P1 T H L cap) (@dsl_take S2 P2 T H L cap).
Proof. unfold dsl_take. rsolve_with ratom4. Qed.
Lemma dsl_hget_R {T H : Type} L kind : RSD (@dsl_hget S1 P1 T H L kind) (@dsl_hget S2 P2 T H L kind).
Proof. unfold dsl_hget. rsolve_with ratom4. Qed.

(* ------------------------------------------------------------------- *)
(** *** DslPrimD: output (the stdout model in lockstep: Spec/RSimProg [stdout_fwritex_sim]) *)
Lemma RW_get {T H : Type} E (w : dstate (P1 * P2) T H) s1 mo1 s2 mo2 : RW E w s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Proof. intros [HR _]. exact (HXget _ _ _ _ _ HR). Qed.
Lemma RW_set {T H : Type} E (w : dstate (P1 * P2) T H) s1 mo1 s2 mo2 v : RW E w s1 mo1 s2 mo2 -> RW E w (set1 v s1) mo1 (set2 v s2) mo2.
Proof. intros [HR HC]. split; [exact (HXset _ _ _ _ _ _ HR)| exact HC]. Qed.

Lemma emitD_R {T H : Type} bs : RSD (emitD get1 set1 (T:=T) (H:=H) bs) (emitD get2 set2 bs).
Proof.
  intros E w. unfold emitD. apply RSDat_liftP.
  eapply rsim_post; [apply (stdout_fwritex_sim step1 step2 Phi1 Phi2 sub1 same1 io1 sub2 same2 io2 get1 set1 get2 set2
                             (RW E w) (RW_get E w) (RW_set E w))|].
  intros [] [] ? ? ? ? [_ HR]. split; [reflexivity| exact HR].
Qed.
Lemma dsl_vnote_v_R {T H : Type} L fold line : RSD (dsl_vnote_v get1 set1 (T:=T) (H:=H) L fold line) (dsl_vnote_v get2 set2 L fold line).
Proof. unfold dsl_vnote_v. rsolve_with ltac:(idtac; lazymatch goal with |- RSDat _ _ (emitD _ _ _) _ _ => apply emitD_R | |- _ => ratom_prim end). Qed.
Lemma dsl_note_R {T H : Type} L line : RSD (dsl_note get1 set1 (T:=T) (H:=H) L line) (dsl_note get2 set2 L line).
Proof. unfold dsl_note. apply dsl_vnote_v_R. Qed.
Lemma dsl_vnote_R {T H : Type} L line : RSD (dsl_vnote get1 set1 (T:=T) (H:=H) L line) (dsl_vnote get2 set2 L line).
Proof. unfold dsl_vnote. apply dsl_vnote_v_R. Qed.
Lemma dsl_report_R {T H : Type} L what rc bs : RSD (dsl_report get1 set1 (T:=T) (H:=H) L what rc bs) (dsl_report get2 set2 L what rc bs).
Proof. unfold dsl_report. apply dsl_note_R. Qed.
Lemma emit_raw_R {T H : Type} bs : RSD (emit_raw get1 set1 (T:=T) (H:=H) bs) (emit_raw get2 set2 bs).
Proof. unfold emit_raw. rsolve_with ltac:(idtac; lazymatch goal with |- RSDat _ _ (emitD _ _ _) _ _ => apply emitD_R | |- _ => ratom_prim end). Qed.

(* ------------------------------------------------------------------- *)
(** *** DslPrimD: the arena — a malloc PAIR, then the push of the pair *)

Lemma dsl_zalloc_R {T H : Type} L n : Z.of_N (DSL_ARENA_HDR L) + Z.of_N (DSL_BUF_MAX L) <= REQMAXD -> L = Lz ->
  RSD (dsl_zalloc malloc1 (T:=T) (H:=H) L n) (dsl_zalloc malloc2 L n).
Proof.
  intros HL -> E w. unfold dsl_zalloc. apply RSDat_getD_bind. autorewrite with rdmap.
  destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1; [apply RSDat_ret|].
  destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live w) + (DSL_ARENA_HDR Lz + n))%N eqn:E2; [apply RSDat_ret|].
  apply N.ltb_ge in E1. apply N.ltb_ge in E2.
  set (total := Z.of_N (DSL_ARENA_HDR Lz + n)).
  unfold RSDat. unfold bindD at 1. unfold bindD at 2. unfold liftP.
  eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 =>
      snd r1 = dmap fst w /\ snd r2 = dmap snd w /\
      match fst r1, fst r2 with
      | Some p, Some q => RW E (wpush p q total w) s1 mo1 s2 mo2
      | _, _ => False
      end).
  - (* J3 (e): the pair's capacity from CAP and dsl.c's two checks (DH_arena); the grant keeps CAP (CAP_push) *)
    eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HR HC]; exact (conj HC HR)].
    apply rsim_pure. intros HC.
    eapply rsim_bind.
    + apply (HM (wblocks w ++ E) total); [subst total; lia|].
      unfold wblocks. rewrite <- app_assoc. exact (CL.(cl_DH_arena) _ _ _ _ _ HC E1 E2).
    + intros r1 r2. apply rsim_ret. intros s1 mo1 s2 mo2 HQ. cbnp. split; [reflexivity|]. split; [reflexivity|].
      destruct r1 as [p|], r2 as [q|]; cbn [QM] in HQ; [| destruct HQ| destruct HQ| destruct HQ].
      split; [exact HQ|]. exact (CL.(cl_CAP_push) _ _ _ _ (p, q) _ HC E1 E2).
  - intros [r1 d1] [r2 d2]. cbnp. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
    destruct r1 as [p|], r2 as [q|]; [| apply rsim_false| apply rsim_false| apply rsim_false].
    apply (rsim_extm _ _ (mret (true, dmap fst (wpush p q total w))) _ (mret (true, dmap snd (wpush p q total w))));
      [intros s; reflexivity| intros s; reflexivity|].
    apply (RSDat_mret E (wpush p q total w) true (wpush p q total w)). reflexivity.
Qed.

Ltac ratom_arena L HL HLz :=
    idtac;
    lazymatch goal with
    | |- RSDat _ _ (dsl_zalloc _ _ _) (dsl_zalloc _ _ _) _ => apply (dsl_zalloc_R L _ HL HLz)
    | |- RSDat _ _ (@dsl_take _ _ _ _ _ _) _ _ => apply dsl_take_R
    | |- RSDat _ _ (dsl_vnote_v _ _ _ _ _) (dsl_vnote_v _ _ _ _ _) _ => apply dsl_vnote_v_R
    | |- RSDat _ _ (dsl_note _ _ _ _) (dsl_note _ _ _ _) _ => apply dsl_note_R
    | |- RSDat _ _ (dsl_vnote _ _ _ _) (dsl_vnote _ _ _ _) _ => apply dsl_vnote_R
    | |- RSDat _ _ (dsl_report _ _ _ _ _ _) (dsl_report _ _ _ _ _ _) _ => apply dsl_report_R
    | |- RSDat _ _ (emit_raw _ _ _) (emit_raw _ _ _) _ => apply emit_raw_R
    | |- RSDat _ _ (emitD _ _ _) (emitD _ _ _) _ => apply emitD_R
    | |- RSDat _ _ (@dsl_hget _ _ _ _ _ _) _ _ => apply dsl_hget_R
    | |- _ => ratom4
    end.

Section WithLimits.
  Variable L : dsl_limits.
  Hypothesis HL : Z.of_N (DSL_ARENA_HDR L) + Z.of_N (DSL_BUF_MAX L) <= REQMAXD.
  Hypothesis HLz : L = Lz.   (* J3 (e): DH_arena is stated at the zlib target's limits *)
  Ltac ratom_arenaL := ratom_arena L HL HLz.

  Lemma dsl_dup_R {T H : Type} bs extra : RSD (dsl_dup malloc1 (T:=T) (H:=H) L bs extra) (dsl_dup malloc2 L bs extra).
  Proof. unfold dsl_dup. rsolve_with ratom_arenaL. Qed.
  Lemma dsl_cstr_R {T H : Type} cap : RSD (dsl_cstr malloc1 (T:=T) (H:=H) L cap) (dsl_cstr malloc2 L cap).
  Proof. unfold dsl_cstr. rsolve_with ltac:(idtac; lazymatch goal with |- RSDat _ _ (dsl_dup _ _ _ _) _ _ => apply dsl_dup_R | |- _ => ratom_arenaL end). Qed.
  Lemma dsl_buf_R {T H : Type} cap : RSD (dsl_buf malloc1 (T:=T) (H:=H) L cap) (dsl_buf malloc2 L cap).
  Proof. unfold dsl_buf. rsolve_with ratom_arenaL. Qed.

  (** the handles, relative to a destructor pair in the judgement *)
  Section WithKill.
    Context {T H : Type}.
    Variables (kill1 : Z -> option H -> Z -> MD S1 P1 T H unit) (kill2 : Z -> option H -> Z -> MD S2 P2 T H unit).
    Hypothesis HK : forall kind p n, RSD (kill1 kind p n) (kill2 kind p n).

    Ltac ratom_kill := idtac; lazymatch goal with |- RSDat _ _ (kill1 _ _ _) (kill2 _ _ _) _ => apply HK | |- _ => ratom_arenaL end.

    Lemma dsl_hclear_R slot : RSD (dsl_hclear kill1 slot) (dsl_hclear kill2 slot).
    Proof. unfold dsl_hclear. rsolve_with ratom_kill. Qed.
    Ltac ratom_hclear := idtac; lazymatch goal with |- RSDat _ _ (dsl_hclear _ _) (dsl_hclear _ _) _ => apply dsl_hclear_R | |- _ => ratom_kill end.
    Lemma dsl_hput_R kind p n : RSD (dsl_hput L kill1 kind p n) (dsl_hput L kill2 kind p n).
    Proof. unfold dsl_hput. rsolve_with ratom_hclear. Qed.
    Lemma dsl_hdrop_R kind : RSD (dsl_hdrop L kill1 kind) (dsl_hdrop L kill2 kind).
    Proof. unfold dsl_hdrop. rsolve_with ratom_hclear. Qed.
  End WithKill.
End WithLimits.

(* ------------------------------------------------------------------- *)
(** *** The kit's iterators in lockstep *)
Lemma mrep_aux_R {T H A : Type} (f1 : N -> MD S1 P1 T H A) (f2 : N -> MD S2 P2 T H A) :
  (forall i, RSD (f1 i) (f2 i)) -> forall k i acc, RSD (mrep_aux k i f1 acc) (mrep_aux k i f2 acc).
Proof.
  intros Hf k. induction k as [|k IH]; intros i acc E w; cbn [mrep_aux].
  - apply RSDat_ret.
  - eapply RSDat_bind_eq; [apply Hf|]. intros w' a. apply IH.
Qed.
Lemma mrep_R {T H A : Type} n (f1 : N -> MD S1 P1 T H A) (f2 : N -> MD S2 P2 T H A) : (forall i, RSD (f1 i) (f2 i)) -> RSD (mrep n f1) (mrep n f2).
Proof. intros Hf. unfold mrep. apply mrep_aux_R. exact Hf. Qed.
Lemma mfor_R {T H A B : Type} (l : list A) (f1 : A -> MD S1 P1 T H B) (f2 : A -> MD S2 P2 T H B) : (forall x, RSD (f1 x) (f2 x)) -> RSD (mfor l f1) (mfor l f2).
Proof.
  intros Hf. induction l as [|x l IH]; intros E w; cbn [mfor].
  - apply RSDat_ret.
  - eapply RSDat_bind_eq; [apply Hf|]. intros w' b. eapply RSDat_bind_eq; [apply IH|]. intros w'' bs. apply RSDat_ret.
Qed.

(* ===================================================================== *)
(** ** DslRunD in lockstep, over two targets with the SAME statics and pairwise-related actions *)
(* ===================================================================== *)
Lemma loop_live_dmap {A B T H : Type} (f : A -> B) (d : dstate A T H) : loop_live (dmap f d) = loop_live d.
Proof. reflexivity. Qed.
Lemma alloc_this_repeat_dmap {A B T H : Type} (f : A -> B) (d : dstate A T H) : alloc_this_repeat (dmap f d) = alloc_this_repeat d.
Proof. reflexivity. Qed.
Hint Rewrite @loop_live_dmap @alloc_this_repeat_dmap : rdmap.

Section VMR.
  Context {T H : Type}.
  #[local] Abbreviation W := (dstate (P1 * P2) T H).
  #[local] Abbreviation MD1 := (MD S1 P1 T H).
  #[local] Abbreviation MD2 := (MD S2 P2 T H).
  Implicit Types (w : W) (E : list (P1 * P2 * Z)).
  Variables (Lt : dsl_limits) (nm : list Z) (ops : N) (ini : T).
  Variables (b1 : MD1 unit) (b2 : MD2 unit) (e1 : MD1 unit) (e2 : MD2 unit) (st1 : N -> MD1 Z) (st2 : N -> MD2 Z).
  Variables (kl1 : Z -> option H -> Z -> MD1 unit) (kl2 : Z -> option H -> Z -> MD2 unit).
  Variables (sr1 : Z -> option H -> Z -> MD1 (option (list Z))) (sr2 : Z -> option H -> Z -> MD2 (option (list Z))).
  Hypothesis HLt : Z.of_N (DSL_ARENA_HDR Lt) + Z.of_N (DSL_BUF_MAX Lt) <= REQMAXD.
  Hypothesis HLtz : Lt = Lz.   (* J3 (e) *)
  Hypothesis Hops : ops <> 0%N.
  Hypothesis Hb : RSD b1 b2.
  Hypothesis He : RSD e1 e2.
  (** J3 (e) (d): a library step runs from a D-state with room and sound streams (the arm interface field; [PRE1] is the
      Zlib section's [LROOM .. ARM_ROOM /\ OKH ..] on side 1's projection), which reads only the blocks and the handles *)
  Variable PRE1 : dstate P1 T H -> Prop.
  Hypothesis PRE1_keep : forall d d', d_blocks d' = d_blocks d -> d_h d' = d_h d -> PRE1 d -> PRE1 d'.
  Hypothesis Hst : forall k, (k < ops)%N -> forall E w, PRE1 (dmap fst w) -> RSDat E w (st1 k) (st2 k) eqA.
  Hypothesis Hkl : forall kind p n, RSD (kl1 kind p n) (kl2 kind p n).
  Hypothesis Hsr : forall kind p n, RSD (sr1 kind p n) (sr2 kind p n).

  Definition tgt1 : DslTargetD S1 P1 T H := mkTargetD Lt nm ops ini b1 e1 st1 kl1 sr1.
  Definition tgt2 : DslTargetD S2 P2 T H := mkTargetD Lt nm ops ini b2 e2 st2 kl2 sr2.
  (** the witness target: only its statics are ever looked at *)
  Definition tgtW : DslTargetD unit (P1 * P2) T H :=
    mkTargetD Lt nm ops ini (ret tt) (ret tt) (fun _ => ret 0) (fun _ _ _ => ret tt) (fun _ _ _ => ret None).

  Ltac tcbn := cbn [dtD_limits dtD_name dtD_ops dtD_init dtD_begin dtD_end dtD_step dtD_kill dtD_serialize tgt1 tgt2 tgtW].

  Lemma frame_hdrD_R : RSD (@frame_hdrD S1 P1 T H) (@frame_hdrD S2 P2 T H).
  Proof. intros E w. rpure (@frame_hdrD unit (P1 * P2) T H). Qed.
  Lemma chk_enter_R : RSD (@chk_enter S1 P1 T H) (@chk_enter S2 P2 T H).
  Proof. intros E w. rpure (@chk_enter unit (P1 * P2) T H). Qed.
  Lemma chk_fail_R : RSD (@chk_fail S1 P1 T H) (@chk_fail S2 P2 T H).
  Proof. intros E w. rpure (@chk_fail unit (P1 * P2) T H). Qed.
  (*                        (P2 base speed; proof-only): rpure without the rdmap rewrite in its two side goals (5
     autorewrite calls were 98% of 2.07 s); every rdmap lemma holds by reflexivity, and accountD's branches test only
     [r], so the cases split alike on both sides and conversion closes each *)
  Ltac rp_sideC := cbv beta zeta delta [pureD modifyD modify mret ret retD]; repeat (progress rp_case); reflexivity.
  Ltac rpureC mw := let h := rhead mw in unfold h; eapply (RSDat_pureG _ _ _ _ mw); [reflexivity| rp_sideC| rp_sideC| rb_side].
  Lemma accountD_R opn r : RSD (@accountD S1 P1 T H opn r) (@accountD S2 P2 T H opn r).
  Proof. intros E w. rpureC (@accountD unit (P1 * P2) T H opn r). Qed.
  Lemma unreached_stepD_R : RSD (@unreached_stepD S1 P1 T H) (@unreached_stepD S2 P2 T H).
  Proof.
    unfold unreached_stepD. rsolve_with ltac:(idtac; lazymatch goal with |- RSDat _ _ frame_hdrD frame_hdrD _ => apply frame_hdrD_R | |- _ => ratom_prim end).
  Qed.

  Ltac ratom_vm :=
    idtac;
    lazymatch goal with
    | |- RSDat _ _ frame_hdrD frame_hdrD _ => apply frame_hdrD_R
    | |- RSDat _ _ chk_enter chk_enter _ => apply chk_enter_R
    | |- RSDat _ _ chk_fail chk_fail _ => apply chk_fail_R
    | |- RSDat _ _ (accountD _ _) (accountD _ _) _ => apply accountD_R
    | |- RSDat _ _ unreached_stepD unreached_stepD _ => apply unreached_stepD_R
    | |- RSDat _ _ (sr1 _ _ _) (sr2 _ _ _) _ => apply Hsr
    | |- RSDat _ _ (kl1 _ _ _) (kl2 _ _ _) _ => apply Hkl
    | |- RSDat _ _ b1 b2 _ => apply Hb
    | |- RSDat _ _ e1 e2 _ => apply He
    | |- RSDat _ _ (dsl_hclear _ _) (dsl_hclear _ _) _ => apply (dsl_hclear_R kl1 kl2 Hkl)
    | |- _ => ratom_arena Lt HLt HLtz
    end.
  Ltac rsolve_vm := intros ?E0 ?w0; tcbn; rchain_with ratom_vm.

  Lemma snap_slotD_R i : RSD (snap_slotD get1 set1 tgt1 i) (snap_slotD get2 set2 tgt2 i).
  Proof. unfold snap_slotD. rsolve_vm. Qed.
  Lemma dsl_snapD_R : RSD (dsl_snapD get1 set1 tgt1) (dsl_snapD get2 set2 tgt2).
  Proof.
    ltac2:(KReplay.run1z_chk (kr_t_RSimD ()) [] "#$Mmp%1p%2p'2g0000S10g000PS11Q11p,2P!s'$2O2S12g0010S13O2O1g001NS14Q12p,1Tp,1HO3S15g00je!s8'g00@5S16Q16f1f0Q14!sx&!sW,7g00lBS18p,2S1!sE0Q!s_$g00mRS19!sF5p,4get1p,4s!s,$2Ltg00nfS1:Q13g00oCS1;g010RS1<g0113S1=g011RS1>Q1>g0122S1?Q1?Q!s7$!s%$?O8S1@Q1<Q1=!s@2!sI-!sF'!s=%!s%+!si-A!si-!sF2!sI'B!sI7?!s{+O8S1C!sI1>!t74!tW4!tw2S1D!sI->!siE!sF5S1E!sI$@!tZ7!uH1F!sr4!tC0O8g012RO2S1GO!yk$HO2!s$41S1IQ!x3&133S1Jg014FS1K!xn0f0O4O1!sO%Q1;!tH$C!tw-!tZ%!u1%B!s>'G!t83L!t8+5WS1Mg016jS1N!t8J=!uZ4!vt7>!w_9O!t],1S1P!t-'Mg018:S1Q!tRJE!w]-!x'2!t8'R!sI$R!uu/1S1S!t@/9IS1T!v~PO!s+$D!v~'G!vv1U!t'/:\S1V!vqM!z>0!u?0W!sI$AQ!yN+1S1X!x0+;mS1Yg01=@S1Z!t=JW!u<-=!tF7!x<-E!u\4[!tJ+>RS1\g01?eS1]!#5S$1A9S1^!tV52O1g01BE!#4T$=ag01BeS1_g01CJQ1_g00>?O1!s$%g01CoQ13O1O3S1`O3!s$=S1aO8Q16Q!#6L80Q16O1Q16g01DOS1b!#6q7g01E^S1cp,2Lt!tM$G7S1d!#6}Bg01HKS1eO7S1fO7S1g!t?'g01IaS1h!t<:0FiS1iO6S1jpB!#9y$kO8S1l!s4'mO8i201dpB0120S1n!#9=%!#9n/o!uj&2!s@0!#98$Q!#93$!sA1!u4%2!u4%2!uc$!y4'!#4&%Q1JQ!#3x$2!y\9L!{H+Q!#36$!sN:!~7,Q!~2%!sN:!}E,Q!}@%!sN:!|h,Q!|c%!sN:!{~&Q1YQ!{t%!sN:!{&&Q1\Q!zx%Q!zs%2!zs3Q!z=Cp!z=/!wQ3!z=+Q!z8%!wq6!z3'Q!z-%!wx?g01JoS1qO7S1rO7S1s!t0,h!t,:!y|$t!yn'uO8S1v!s4'wO8!yw'xg00XSS1y!sc-O3S1zg00GIS1{Q10g01LE!z;$1O1S1|Q1^!#A@,f0O4S1}Q1|g00W@S1~!zP1f2f1Q!#A%<Q!#@|I!zo<!s[+g00GgS20!tj$!s>1I3!s8&!#Cd$21f1O6S22O4O1S23!{K<!tz,!sR'4!{O<!sR55!{S<!sR56!{W<!sR57!{[<!sR58!{_<f0!{M-S29!{R<8Q1mO8!#3z~!#3z'Q!x++2!x+-K0!x+1:!x+%;!uX%<!x+<!s}-!sR&=!x+<!sR5>!x+<!sR5?!x+<!sR5@!x+<!sR5A!x+<!#4e2!sY%!#4fDO8Q1wO8Q1zO9i211l!~g$1Q1{Q1|Q!}}$Q!}x~!}x/!}-5!|l5!|R5!|85!{v5!{\>!#4j11!vS0S2B!vR7S2C!vY'!{oy!{&5!zh5!zN5!z45!yr52AQ!~8A!xz'!xu-3Q1K!#8-22D!s>$!#8%~!#8%-f0O1Q!w<~!w<~!w<'!y`:E!w?3i221z!wD$2!wD&!w2~!w27!x\21!#4$$F!wE~!wE%!xT'E!zI8!v''1Z!zI4G!v=~!v=32F!y:4!#4Ri1Y!uu%!y>$S2H!yE7!{b~F!w?C!w,~!w,~!w,6!yY2!{F$!w=+I!w=~!w=9!u^3!#3yZ!yH=!|V9V!|V4JQ!xO~!xOz1M!|D%!w~$S2KO!x%~!x%}!z4<!}@9!wo~!wo~!z12!}-&!x#&LO!x#~!x#j!yt9!|l9T!|l4MQ!w{~!w{h!|Z'!wR$S2N!wU~!wUhL!wUL!wC~!wCm!yK2!|-&!wS&O!wS~!wSU!y25!{l9Q!{l4P!wO~!wOW!{Z'!v~$S2Q!w%~!w%RO!w%H!vo~!vo[!xe2!{-&!w#&R!w#~!w#?!xH1!zl9N!zl4S!v{~!v{E!zZ'!vR+S2T!vU~!vU8R!z@E!vC~!vCH!x#2!z-&!z#w!wE%!u|1g01M[S2U!sy3!$'z%!u]Y1JQ2D!#pz72S!#pi72P!#pX72M!#pG72J!#p672G!#o}?}!#olF2VO8S2W!vqM!sV$XQ1mQ1wQ1zg01O6!sW,!sI%f1f0O6!yz51f0Q2WQ2X!wV$eQ15Q16Q!wR/!#q,,6f3f1Q1gQ1sQ1kQ1u!t<%PO!s{0!#q;+fQ1rg00Q]g01Qcf0O1i231i!xd$3f3f1O9!t`0!t9'!s-%!t;/y!sK3O3!t|'!#xs'SA!tU-f5f1Q1i!ui7!s@$jQ1t!ui%i242a0!tb$4i253w'!s3%5O>!sb5!ta$lQ1v!sb'61a!sT$6i272w'!s2$7O>!#jL4!#kK3Q2:f0O6S2YO4S2Zg01TXS2[!sM:O6!#pM4!#qL3Q2!xT$S2\O4S2]Q!st+!sH3O6!#ki4!tU$^g01UlS2_!tU>!#qP2!t;$`Q!sZ+!t;7T!t;7ag01W?S2b!t;>T!t;7cQ!sZ+!t;7V!t;7dg01XVS2e!t;>V!t;7fQ!sZ+!t;7Z!t;7gg01YkS2h!t;>Z!t;7iQ!sZ+!t;7K!t;7jg01[AS2k!t;>K!t;7lQ!sZ+!t;7^!t;7mg01\VS2n!t;>^!t;7oQ!sZ+!t;7!#4F6!#;Bt1JQ2l!#8c8]!#8c8`!#8c8c!#8c8f!#8c8i!#8c>2o!#siI!#y#{2j!v19Z!v19^!v19a!v19d!v19g!v1@m!#vtQeO:!yYO7!$3m$]fS2p!sF5O4S2qQ1n!w5<oQ16Q!s`%!sA1O4S2rQ1x!td'!tbSQ2q!s/$!{^_g01_5S2s!si7eO5S2tQ!$7LIQ!$7G9Q1cQ2!#=v$O7Q1kO8!$/&$!$/#&O8S2u!vY@rQ!$6-bQ!uW%!sd3qO5S2vQ!$2fdQ2vO1Q1rO7Q1u!uW7w!#>?&81w!s<$8i291E!s1$9g00YdS2x!sz/2uQ2wO5eQ!s=0g01`IS2y!xDCQ1eO7Q!sN%!v6@1qO7O5eo").
Qed.
  (*                        (P2 base speed; proof-only): rsolve_vm split into one sentence per vop sub-case (digest,
     count, last, live, slot, obj, alloc, unknown): rvsplit makes the chain's own case split on the sub-op tests and
     stops; each case is then the chain's continuation, as before *)
  Ltac rvsplit := cbv beta; rdmap_if;
    lazymatch goal with
    | |- RSDat _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; [| rvsplit]
    | |- _ => idtac
    end.
  Lemma vop_checkD_R sub : RSD (vop_checkD get1 set1 tgt1 sub) (vop_checkD get2 set2 tgt2 sub).
  Proof.
    ltac2:(KReplay.run1z_chk (kr_t_RSimD ()) [] "#0u'p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0010S10g0000S11g000PS12Q12p,2P1p,2P2O2S13Q10O2O1g001NS14Q13p,1Tp,1HO3S15g01M[S16!s;'g00Q]S17g005HS18Q18f1f0g01a\S19p,2S1!t0&!sl&4S1:Q!s@%!tJ$2!s@/;Q17Q18g01boS1<!se5Q18O5S1=g01d<S1>f3g01dYS1?O2S1@Q18Q!sC$f3S1Ag01fQS1Bg01fnS1Cg01BeS1DQ!s%$g00>?S1EO1O1S1F!s,%Gf!uu$S!uP$lBS1I!tR5g00@5S1J!tw$0mRS1K!sK5p,4get1p,4s!s,$2Ltg00nfS1LQ!wN$oCS1Mg010RS1Ng0113S1Og011RS1Pg0122S1QQ1PQ1QQ!s/&PQ1QO8S1RQ1NQ1O!s@'!sC+!sI-S!sI4Q!sI3T!sI$!sr+P!t:-!t=1U!sr1P!sr6V!t=7!u4,O8S1W!sl7!t71X!tZ-!t:5!sI$Y!t}1!sl7Z!uN=!u'1[!sI$!u1%!tl%[!vw7!t+/!tL4!to4\!si-!tF:]!tF4O!sl/!tI/!t@0!vz6!sF6P!sF9Q!t14!sF%g012RS1^O2!s$'S1_!s3,O2S1`O2S1aO2S1b!s?/!s$-1g01BE!{>%=aS1c!|m$1CJS1d!|{$!|s&eO1!sR$CoS1fQ10O1O3S1gO3S1hO8S1iQ1Jg01IaS1j!~Z8Q1QO6S1kpB!#4w$lO8S1mQ!}\7Q10!#3P$gLS1n!#478o!sK$!sc84!sS13S1p!su%]fS1q!su9rQ1p!su:J!u3$!#3-HQ1L!tf$M!{/-!~-%!}i/U!y\4!|M%!|0%!{k/!{N5!|N2!z]1s!sI-!z-2!sI't!sI'Q!so7!sI$u!tC-O!t74!t%&O8Q1^O2S1vO2S1w!z1,x!s,%y!z-;S1z!vD%g0133S1{f1O1!vV1W!u~-\Q1wO2S1|!sd'}!sR'{g014FS1~!w[0f0O4S20!sy6^!sf$21!tL+h^S22Q1>f1Q20O2O1Q1gO3!s$,S23O8!xn$!{8;>f2Q!tN31O4O2O6!{M&24O8i201dpB0120S25O8S26i214want!s<$1S27O8S28n010!s#$20101S29!#;Z$Q!#;r%j1S2:O2S2;!s>'AQ1BQ1CQ1eO1S2<!#;G%2=!{0~!{0CU!w|'!yS2!zj32>!sI$uQ1a!y@;!wU$S2?O8S2@Q1lO8S2A!#37?0>dS2B!~@82C!#37<!#3t%kJS2D!sc9E!sc=p!vs$r!s/'=g01l\S2FQ1cQ1d!#6>&2Gf2O2S2H!wa~!waN!wD,!#<57!#@41!#3'52IQ1v!x#:!x1-S2J!|}+5WS2Kf2!~K8!t^0O!t@1!tF1L!sO-!y|%s!s8'_!tN5!yY&MO3S2NO3S2OO8!y`&P!wPm!u['Q!uV4xO1S2Q!sD,!#5A,!#4v&2K!t?$0Q1>f2g009?S2RO2S2Sg016jS2T!#565U!sZ-!z#$EO1O2S2Vg018:S2W!sZ6X!sZ3!#=s'2YO2S2Zg019IS2[!sb6\g01:\S2]!sB6^!#4e,000!s4?S2_!uw+!#7/&Q!#7&'_!#7&5!#7-$`!#7-F!uS'3Q!v^%aQ!vY31O4S2b!sP/!vY-cQ!vT3!sU$d!t#0!vG$eQ!vB3!sP$fQ!v=3!s=$g!v=M!#9--hO!#8]1!#97$O8!#9%&iO8S2ji223sel!s;$2S2kO8S2l!#9>2m!#9>0m9S2nO2S2o!#9>3EO1!#9;&!#AE~!#AEA2I!s2$tQ!#F47!~3'qO8S2r!~+&s!#8%=Q!#8J>!#7e2Q2Fg01nQS2tf!y-$u!u~~!u~L!#B+61S2v!#3`02M!|=%wO8S2x!v8&y!#5>mv!#4x>g01;mS2zg01=@S2{!#315|!~\>|!#B`7}!~XF!t93!#B`1~!|X9S30O8S3!s4%1S32O8S33!|I234!|I1ogS35O2S36!|I4!#6L'37!|Q&38!yQ~!yQI!#Sz'!#=\4!#<?%39!sm'`!yz62!|~,3:O8S3;!yl%3<!|~[!}GY21?S3=!v/$O1f2O2S3>!v{~!v{N!v^,!sD+L!wA-!#@7$X!#Ac/S3?!w1;S3@!|q,!#Aa8!#W&%t!t,-!#P@'!#A80!x#'AO3S3BO3S3C!#A4&3D!v\m!u%9!#A+@g01>RS3Eg022YS3Fg01LES3Gp,1HO1g023nS3HQ!s7'Q11!s2+O1S3Ig024B!s90JQ!sd-4gS3Kg025BS3L!}Z$>g025`S3Mp!#4;$2S3N!#>f$3OO1S3Pg0274S3QQ2ag027QS3RQ3Nf3O2S3S!w|%TO1i231epB0123S3U!tA/8iS3VQ!sJ%41x!sJ$4S3Wg01A9S3X!#5d43YO6O2S3Z!#5k6g029GS3[g029dS3\!vb$3Z!#AX:3]!#5~@3[Q3\!wd$3F!vt,!w$/3IQ!vb-Q3KQ3LQ3PQ3QQ1>f4!vJ&^Q!v5%4O2S3!z+$S3`O1!v0'a!sg-VQ!s@+4S3bQ!uy31O4S3cO6!zi$!#7S&3d!#A,A3eO8S3fi254kin!#S\$5S3gO8S3h!#7c2i!#7c/2:BS3jO2S3k!s>&!#7G~!#7GB!#N$$!#3P%\!#Rd:!}y'!}j$m!}r&n!#6zf!#Qa$05hS3og02;ZS3pg01E^S3q!#6f%O1S3rf1O2S3s!vG~!vGR!sD;!#[g$2S3t!vh82O1S3u!#4B03A!|K%v!#5m%!u[9!#43+8g02<8S3w!sL7!}Y$O5S3x!sX-!#6bku!#6bTQ2zQ3NO1S3y!#3f4!}~&1!#BS63z!s,%{!#3ZARQ!#6M%!y9$|!#=,$}!~&,~!}l&3!~285S40O8S41i264slo!#^J$6S42O8S4!#Bg24!#Bg02=LS45O2S4!#Bg7d!#Yp+!{,$4!#Bq&4!~P~!~PD!#mv7!#X+/49!sI4!#XO24:!#C0:!#32%4;O8S4<!#32$4=!#C-{!sG%E!sGB!#kn%!#6m$oQ3rf3O2S4>!wM~!wMH!w0%4:Q!#3591S4?!|k,3!#33%S4@O3S4A!#36JQ!#31:3O1O5S!#@Q,!vA'O!v7m!u7/4!#Dy8X!vG-t!s8'_O2S4C!ym4D!~s$4E!ur+!},'3SO1S4F!u/~!u/5s!u%-!#cK&3?O2S4G!x1/H!x11!so6!#m{&!s^+1S4I!sO&!#66'1MQ1_!v#+J!v#%K!s,%L!s,%M!y%?g02>cS4NQ11!#v8$1S4OQ18p,3sr1Q3Ng02?ES4Pp!#Es&4Qg02@VS4R!s9,SO3S4TQ4OQ!sp,Q1=f0!w@y6!vO/3?O1S4U!sD,5!#9{7!wt4!#|^7!#sE,O1S4V!sY'{!wk/!#:c&3Eg02AgS4Wg02C9S4X!u#$!v1%YO1S4ZO1S4[!u8'!st,g02DPS4\Q!sM%]O1S4^!sD'8!v`'g02EbS4_!sL$!y21!#3;$]Q!#hn2UQ!#|b-!u;%`Q!#{\%!#:V/0S4a!v<'!#<j-L!#H_%4O1Q4ZO2!#b<$4]O2S4b!#IZ9!#=3%4c!s,%d!s,%e!#=:A!t8'5O1Q4WQ!v\'1O2S4fO1S4g!tL%4Q4\Q!s8%hO2S4iO2S4j!#=b'4kO8!y}y!y_,!yu/!~U9!wL0[!s8-T!s+-\!w|,!x0&RQ!#4},!s$1!~2'l!vl%m!s,%n!~'&i271ri286streamn101127000211128!#@W%7!#@m2!#@{5!#A93i296want_h!sF$9O8i2:!s8%n!s8$:!#As%5S4oO8S4p!#AU&qO8S4r!#AU2sQ!#AU/G8S4tO2S4!#cD:!#Y\3!#Av+FO1S4v!#DI$S4w!#=@~!#=@AtQ!#Ip'!#Iv/U!#]C<!xA,xO8S4y!#A=%z!#@SZ!u]~!u]Gx!u]=S4{!|>,0!#6742Kg02HQS4|!u-0f1O4S4}O!#Vr5Q1>f0Q4}!#J264~!#e_C1Q!t932!#e_/5!#Tt'O8S51!#U=8S52!wP~!wPB!#3f-!#y_>!#Q31!s\$49!#{WF2!x$$53!x$,3O1Q!#?9%54!#3~%!#3U>!s4ii2;5avai!#s?$;S55!$B\$Q!$BW$!$B|0!$BW$56Q!$BC$56Q1!$$U&!sO3!wk-!sA1!wk%2!wk%2!wk&hO8S57!ym,!tE4!$8B$58!yX'9O8S5:!tJ:!#=l$np!$E465;!~A,!s^34!sS13S5<!sp$q!sp9=Q5<!uth!za%!$4{%Q!$4v0!$4S+!$2~%!sq+f0O4S5>!}v;1Q5>!}v75?!}v/!w/6!$49+!t9,!#pW05@!}v&0S5AO8S5B!#_z%5CO8S5D!#:115E!yC&!$3u$56Q!$3^'!vV`2?O8S5FQ!x{%G!x{?!$2%$!x15H!x{=!s^%D!s^9I!s^<!yI%!y2&!uc%!|1h2OO8!u`&J!z3m!$--8!$,~J2S!$&7%!zR2!sF+V!$&$%!sF2L!sF'Z!$%v%!sF2M!$%v%!s=2N!yn-!$,5B5O!{~>O!#H#9S5P!|&G!u2%a!ur41O4S5Q!sF'c!ur4!sF$R!sF'e!ur4!sF$S!ur4!s=$T!urM!}_/U!#jcA5VO8S5W!s4$2S5XO8S5Y!}u3Z!{/'o!s/'p!{8hqO8S5[!{;&\!}=?!}^>!|~6u!tlhwO8S5]!tl&^!}%n!$%q?Q2z!$$T%!{c2!$5E=5!$5E6S5`!{2F!t93!#861a!$%g95bO8S5c!y['dO8S5e!yM3f!wV&!$%X$56!#ps+!vd`3:O8S5g!w_&h!yMZ!ynV!$#N'!u5aC!#7n'i!ykm!#|hVQ3E!#xRBUQ3W!#wU%!zM2jO6O2S5k!zT8!#Vg$1O1Q5k!#6i;l!z]A!#zFKaQ!#yI'!{-0S5m!#yI15n!#5dBoO8S5!#Sf$5S5qO8S5!#Sf25s!x}'k!{=qlO8S5t!y1&u!{=g!tl%s!tlhv!zt&!ss9!#i_4!sG3!#uj&5v!#uj2!tfa{!y\B!#t3+5w!#t3A5xO8S5y!#YT%5zO8S5{!xl3|!vu&4!#5'&4!xlh4;O8S5}!xl&~!#5'z!sG&I!sGC;!yV,4!#5Lg4A!yVd!#p7$60!sS056!#p7+!toaE!to+!um%F!s|hM!um@!#li+2Q3NQ4QQ4SO3S61!#lI156f0!t]he!|<A!#fe,62O!{?in!ux&!#dan!s<$9!~,&!#dM+63O8S64!}w&65O8S66!}w267!xO'!#6a9!#>64!#d#'!v#axO8S6!#>9%69!}V[!#>ZU!#aTC!#`<%!sq+f1O4S6:!#EG:0Q6:!#EG66;!#EGC1!t94!#aO06<!#aO,6=!#=C8S6!#4Ag54!zX'!z>>!s4i!u0$;S6?g00XSS6@!v5-O3S6Ag02Il!wE,f0O4g00W@S6B!sQ,7Q17f1f0Q1:Q1;Q!sl/7O3O9eQ1!#`J$>f4Q1?O2S6C!v/$8Q!sm/8Q18f5f3!s0$=f!#^j$!#ld'Gf!#bw$6DQ1mQ!$go2!sR'>f6Q2:O2S6E!se02<!se'FQ2AQ!$V>36G!sh0nO2S6H!tO1!$V9%!sm&IQ2sQ!$Mb2!sj/35O2S6J!sj037!se'KQ3<Q!$=d2!se0jO2S6!#W6$=Q6KQ3nQ4!t=>4!t=$M!t=04!t=+NQ4=Q!#qH2!se0tO2S6!$'`:!#q@94vf3!t-%PQ4zQ!#jN:!s{:!{z-!#jKJ!#hc-6!#hc+6Q!#hcoS6R!sE?Q18!#;>%8Q56Q6DQ5:Q!#b92!sC'!#b?&6FQ5GQ!#Wh36S!sF'H!s/'IQ5\Q!#Qj2!sC'J!s/'KQ5hQ5r!sL9L!sL-uQ!#DY2!sC'M!s/'NQ5~Q!#:-2!sC'O!#:'J6PQ69Q!#5q:!#5nf!xU$!#5nlS6T!xU@6AO9f0!#4,+!#yc$6!$he$!#4h56f!$=V%f0!#4P:!yM$!yD7!t:'6!v93!#5g%iQ57Q1lQ59Q6Ag01O6S6V!vJ,!|0$hf5f3O6!tg0JQ1J!sh-!#7@-JO3S6W!#7C&Jg01SAS6X!uK-f7f1Q1Q!sy28!s@+kQ58!u0$ei2<2a0!xZ$<i2=3w'!s3%=O>!#809mQ5:!sb%!uk00!sJ/oQ5;Q27Q5C!uk$2KDS6Y!sR'!uc$4!t+00Q10!s`-!uc/0O3S6Z!uc'0g00jeS6[!uL625Q5A!t>$0GIS6\!s}$~!%8v,!#?j$]Q10!uQ58f!#xhn!#q,B!#Aj,!#_`2f!$~&-S6^!#AA+_O!$bKCf1O2S6`!#A2+a!}vi!uMJ!#rA2g00GgS6b!wJ$!s>1K0!u7&!%=u$6cf2O6S6dO4S6e!v;<Q6eO2S6f!#[E4!#t,SQ!te5Q6cf3O6S6g!#Do-O!|8%i2>1z!|%$>Q!yr%!y`~!y`M!{H22O4S6h!v^>hO2S6i!v^@!yq9!t723O4O2S6jO6S6k!vG+!#8yf_!x:A!{D/l!wb&!w]&!#7&67f1!w9^0!w986]!#L5=]!#L57mO8S6n!u{M!sV$o!wZ?6i!u~'!vL@!sL,6AQ!#9o26mf7f1!#9o67f1Q6nQ6oQ!#9_,Q!#9Z09f1Q6j!#9Z6!s@$k!tc=!s[$!#9t$?2a!#?P$?i2@3w'!s3%@O>!}fJ1O6S6pO4S6qg01[AS6r!sM:O6!%4{2!sy,!s9+g00I!s8'!#4H%s!t2%tO4S6uQ!t,+!sl-s!t,&!#<Z8!~iw!zV:u!zV>u!#jS6!$63D!vQEQ6s!#7b$v!#641!#9nw!up:q!up>q!upB!z_6f!#8K1eO:!xL926Q5B!sI%!#Az$!#As@28Q5D!{a'A1bn0112A01!#H@&212A!s`54!#~_%=Q6U!#Ev<Q6U!#Ew;eQ1>f5!#Se%w!s}%!#G,A!#T00!#P;%x!#T06!sR'>f7!#T,%y!se0!#T,&!sj&z!#T,6S6{!sm/!#T0$|!sm037!sh'}!#T0@7!#T0%~!vS'}!#T0@7!#T0$7!uk14!t='71!#T0@7!#T0$72!#T0S4!t-%3!#T0~!#T087!#T0+7!$=mbS75!#NK?1!#Sz0x!#ST6!sC'y!s/'z!#SQ6S7!#p/&6!#pA&6}!#ST>~!sL-!#ST;7!ti'71!#ST=!xM+!#341!#ST473!#ST~2LtQ7!#bDbS77!wy@!#R2%6F!td$!#3057f5!s0$=f0!~p;!#S7$!xY6!#S7=6f4Q2@Q5F!#S7'!#@A32?f6f4!#@A6!sc,!#@A<8!#Ru;8!#Ru0!#7sB!t;$AQ5G!#Rh=!sJ$CQ5HQ2kQ5X!#Rh$L[S78!sR'!uA$!#Rh5!s`,!#RX,!t288f1Q2EQ5IQ2iQ5V!t2%N1S79!t2+8f1!t27!s`,!t2/!#S_3:f1!%-j-Q2Gf3O2S7:!#4Gl!$>--3!%86+7;O8S7!$m@%7=!t>}!s3&!$?FJaQ!%Ev'2cQ!%EN'2eQ2\Q!%D]O7!$GN=7!$GN6!#C:G!$>K&3^Q!%D<-4!%D<,7?Q!%D$-4!%D$$7@Q2fQ!%CXX!$7:97A!#5n,:!#5Rg!y+$B!#uI$7C!#E;l!y+d!$E8+cQ!$D|+eQ5MQ!$DTO7D!y+>D!y+F!#FN4!y+1!$D='7?Q!$D%'7@Q5SQ!$CYX!xk;EQ6A!#Xz%2]!#_n27FQ!#Y46;!#Fj'7:Q!~T~!~TV!%N,0Q6vO4S7G!xc,!%Mw1!sG&H!xx,!%Mn1!sG&If0!y4OJ!y4>J!#3:f!u]3!#OW73O6S7KO4S7L!yc,!uw3!sG%M!yx,!uw3!sG%Nf1!z4gQ!#3m'!~u~!~uU!$NO1Q6dO4S7O!yM3!sG3P!yM3!sG3Q!$NR2!s>$!vgL1S7R!y`>RO2S7S!#3qc!us4gO4S7T!yI3!sG3U!yI3!sG3V!us5g!usO!y\>!#b-,!#4i$!#4W~!#4Ww!#4B-!#4,-7I!#7,12O4S7W!yIOX!yI>X!#4'e!#3T-!#3?-7N!u123O4S7Y!x_h!#3=~!#3=\!#3$-!~k/7Q!#8}PZ!wx>Z!#?3e!~'/!}n/7V!#7|i!}F42[!#?13[Q!}X~!}X~!}X2f0Q!}E3S7\!xNA]!xN>]!}H}f1Q!}53S7^!xQZ!}8~!}8xQ!#63P!$^d=7_!}9~7VQ!#5yi!#;Z4!}$~!}$~!}$4!#3S12O4!}86`!}8Aa!xM>a!#;Z}!u113O4!}H6b!}H~!}H~!}HI!#5qBc!w_>c!}-u!#5U[!#;$4W!#;$3dQ!|~~!|~~Q2cf0Q!|Q3S7e!s73f!ws>f!|Tqf1Q!|#3S7g!|&~!|&~!|&<!#4cA!$2A=7h!|&vb!|&k!{p~!{p~!{p%!~722O4!|$6i!s73j!wq>j!#9Vq!to13O4!|86k!|8~!|8~!|8/!#4,4l!w'>l!{vi!#3iM!#8`4T!#8`3mQ!{n~!{nuf0Q!{A5n!w<>n!w<:S7o!{DNf1Q!zo5S7p!zr~!zr{!v\4q!v\>q!zrjk!#7P]!z`~!z`w!|s22O4!w:6r!w:>r!zp<sO8S7t!#79L!tX13O4!wO4S7uO2S7v!wU'S7wO8S7x!{4~LtQ!}11!yV5!|f>!y5-2!xy&!y25<!$g$-!y-w4!$#E,yO!%i]>!t8g!z@52!z@87!$BV87v!ye:z!#5WC!ve%0Q!$=L$RO2S7{!yl24O4!sK/!#~['!#>B1!sM22YO2!#Q014O4!#es14!#kQM0O2S7|O6S7}!#78>!$ybh!xb$!${A<!ssRz!{sB!uL$~!{v>!$4t9;f2Q7<Q7B!$4t<7;f;f2!$4t6!sc,!$4t<=!$4t;=!$4t0S80i2B2a2!}p$Bi2C3w'!s3%C!$5+6!tK$=Q7C!$5+5!uT0t!w+MsO8S81Q7w!w2@!#5_+82!vO8s!vO@tQ81!vOB7|!vO;7}Q7~!$8E,B!v?Bx!z<?81Q82!$JT&!$IU7!#vR3pO4S83g01TXS8!&u-$!sF0!$Qt&!#}p3tO4S85Q!sZ+!sA-!$QI&!#wF3!t;$6g01UlS87!t;>W!t;78Q!sZ+!t;7[!t;79g01W?S8:!t;>[!t;7;Q!sZ+!t;7]!t;7<g01XVS8=!t;>]!t;7>Q!sZ+!t;6!xw4:f!$Ix&2HQ!&Yc~!&Yc$!#9z-0!#A<>SQ85!s2'VQ88!s2'ZQ8;Q8>!#7}K1S8?!#Aa:0Q8?!#QnZ1!t_'!#{,A!wN2v!#~[i!#B-$2HQ!%WV~!%WV4!wyC3!wy-6!wy-9Q8<!wyO@!wy>@!#JpW7S!#D@?!$Xf7:!$^4;!$Ri&7A!#=Y:!$Me'7EO!$HY-?!s+$@!#7:68f1Q2jQ5W!sU-!$I0BlQ5Y!#7I=!s[45f3Q6GQ6S!#;_%!%,7%!$M0A1!$UE,!$XS&!$UJ$8A!%,Z@8!$XP$8B!sj037!se'C!$XP6S8D!sh0jO2S8!%/r&8C!$XS@8!$XS$8F!t@04!t@+G!$XS@8!$XS$8H!xhB!$XS45!t-%I!$XS~!$XS88!$XS+8JO!$XSRS8K!sE?Q!#Fu'8Q56Q8A!%+J=!xU%56Q8C!$Wt6S8!%+D&8E!sO-!$Ww;!x2%56Q8G!$Ww=8H!}8B!$I/'8I!$Ww~2LtQ!wE$!$WwPS8M!wE@!#Hn%6zQ!}_:8f!&B:%f0!}B;!$Wi$!w}6!#Is=7f5Q2rQ5[!$Wi=qf7f5!$q+8!sc'!$q+@!#Is89!$WiP!t;$sQ5\!#Ic50!sJ/CQ5HQ32Q5dQ6AQ!$Wd,7f5!$VX6!s[,!$VX?9f1Q30Q5b!$JD,{!#dU28NQ!#\s6:!#\s'2uQ!&g&~!&g&0Q2zf0O1Q!%&t,8OO8Q6a!#?P:uQ!%e}~!%e}C!$DZ$8P!#^4<8PO2S8Q!#>Y4!#bGD!t:4!%%m1!|C6!#b?/!xJ~!xJY!z>22O4S8!$GK=8R!#B15S8SO8S8T!#G-A2!t:23O4S8UO2S8V!#Rh+WO8S8X!yo~LtQ!z~%l!#`~?FQ2!&?x$8Y!wj%!#Rw6!#a0vvQ2NO3S8Z!#`yt!xz-!#`c6zQ8U!xh88V!xa6[!#`_E!x^14O4O2S8\O6S8]!#^w~!#^w$!v`$!#^wj!ue1!~{5!uL%^!#^wT:f2Q2xQ5]!#<&=wf:!#[N8!sc,!#<&<<!#<&;<!#^w2_!#K=B!t>$yQ5^!#^j=:f2Q8T!vwMSO8S8`Q8W!v}@!#3$,a!vB78S!vB?8TQ8`!vBB8\!vB;8]Q8^!#NVH!t;$X!z/?8`Q8a!#^j@!#9Y2pO4S8bg01YkS8c!#['=!&{{0!#['%dQ!sZ+!sA-!#[';9!#[''8Y!#4%x0!#o6+8e!#5;~!#W%7zQ8d!#V0=d!#V06!#[#D!wA4v!#>U?!#K&%Y!#4Hge!#5=m!vbLb!vb>b!vbB!~=6Q!#YhT9f1Q31Q5c!#IpL33Q5e!#XQN6f4Q6{Q7!%<h%!%&a%!#MpB1!#We0!#UC%f!%17@9!#Wb%g!s9&8f!#Wb6S8h!sY/!#We$i!t@04!t@+j!#We@9!#We%k!}3:!#We<6!t-%l!#We~!#We89!#We,m!#WeES8n!sE?Q!#WW1f!%0#=!w`%!sL&!#W-4S8!&6S&!wV%56Q8j!#W1>k!}f9!#W15l!#W1~2LtQ!vi$!#W1BS8p!vi@!#@r%8!%ia;9f!&KU$=f0!{q;!#V{$!wI6!#Aw=8f6Q3;Q5g!#Aw<3:f8f6!#>[6!sc,!#>[<:!#Aw;:!#V{P!t;$<Q5h!#V{=8f6!#V{&gQ5q!#V{18f6!%-U86!%/aI:f1!t,'eQ5o!t,2:!%/\8!s[,!#X&?<!%/\1!'7C+3O2S8q!~pm3@Q4@O3S8rO8S8s!%/T$8t!t/p!#3y'!$6UK!&7+D!&58$!'2B$8!$/f8!&6p+8u!#svW!'25_7{!'#'%5O2S8vO2O2S8w!'2''8!'%>,3VQ!s@+4S8yQ!'1o2!#3T2!#4_$S8z!#50,q!#4lg!xt${!%/D$8|!#A=l!xt~Q!&<f%8}!xtC}!#tqW!xtK8xQ8yQ!&<O2!x%;~!#c<%3IQ3X!#c<290Q3I!#5K4=!#]p'8qQ!}Z~!}Zof0!wc$91!wcB91!$A4:92!}\i!wf$f1!we%S93!#JpBqQ!{g~!{gp!&Co1Q6dO4!w<%4!w<C4O2S95!{|~!{|%!tp4g!tp%!#fmAi2D1!&eZ$D!|:&!|$~!|$~!|$8!~V22!wz'6!wzC6!|8<7O8S9!|;m!tp23!tp'9O2S9:!#\4'9;O8S9<!|T~LtQ!~d1!zN5!~->!#hY'DQ3>!yG%!yX5>!#hOv!yT/4O!'5;%9=O3S9>!#ZLs!t;3!zi52!zi899!z/89:!y{:?!#75F3O!'LzZ6Q2RO!'Aw&!z,$@!#7W$A!#Ar&!sa-VQ!s=+4!zl24!#3h&S9BO6S9C!#jD~!#jD$!xC$!#\,j9!&nQA!uL%D!#jDT=f2Q8sQ8{!#OK<8rf=!#g$8!sc,!#OK<?!#OK;?!#OK5!$Fl=!t;$tQ8|!#jA==f2Q9!vtN7O8S9EQ9;!vz@!#53,F!v?797!v??98Q9E!v?B9B!v?;9CQ9D!v?M9!&vm?9EQ9F!#jA?!#=13pO4S9Gg01\VS9H!#jA<!'Vp1!#jA$9IQ!sZ+!sA-!#jA;<!#jA'3>Q!'^u~!'^u40!#=OVUQ3WQ9I!#;N$J!#=@=0O1Q9J!#Q,]1O!&`tN!w2-v!#B9C!#=1$3>Q!&eD~!&eD4!w7^G!w7%K!w7CK!#OHW95!#jQT<!$E;C8zO!$E;B8~!$E;J:f1Q3fQ5p!#^]MhQ5r!#khN7f5Q8DQ8L!#6m%!$CB%!#b]A1!#kh0!#iF$9L!$Ct@:!#k5$9!&JS3!se&!&JS7S9O!sh0tO2S9P!wLB!#k847!t1%Q!#k8~!#k88:!#k8+9R!#k87S9S!s71!#@;:!}x$9L!$Bd=9!&H3&9!&H37S9T!sF'P!zdB!#\R'9Q!#j\~2LtQ!v5$!#j\4S9U!v5@!#jN&fQ!zo::f!s>$!#jN$!zW9!#jN$!vm6!#B%=9f7Q3mQ5t!#jN=lf9f7!#>h6!sc,!#>h<;!#B%;;!#jNP!t;$nQ5u!#jN=9f7!#hj%42Q5z!#iG19f7!#iG6!s[,!#jNB;!#iq'40Q5x!t,2;!#jN8;!#jN7!'^%$2O2S9V!xa;?!#O7wuQ!#N}$WO!']:b4O1O5S9X!sS-!ttn!#3z'!'VH83!#<y5!'i=7!%_i8S9YO8S9Z!#@T?RQ3|f4O2S9[!#Gt+\O8S9]!#O-$!#NI~!wg$5!&pj_!wg&^!wg3!tfa!vW$_!#?t?!vM-`O8S9a!vM:!#4G=>f2!yJU4@O3S9bO8S9c!uGM!sV$d!#5W<9bf>!#MA8>f2Q9cQ9d!#5W=@!#5W;@!#PZP!v0$!|o=9c!~,/!xQ89d!yg%!#6?3!yc/!t8&4BQ!&w;/!~8w!#[&L!'tO<2!#b%;!'^8B!~<$3O2S9!&?R,!zg%S9g!|Bq!&wHA!tP7h!&,`$OHS9i!wo,\f3O1!zM$5!y8/!#K:+!s/&!x2-!&Zi,!sD'O3S9j!zo&!u^,!}<6@f1Q9ZQ9_Q9\Q9`!|+8Yf@f!&L07!sc,!|+=Bf1!'xv,2O2S9kf5O2S9l!|A7Bf1!x?<!sX$!w$<!su$AO9ei2E2a3!w+$Ei2F3w'!s3%F!}&7!u9$]Q9a!}Yb!|o/4BQ9g!#7}F60Q9h!#XH?!tO4=!#W3'9V!}jp3BO3S9m!#>rc2O1O5!#3]~!#>Y%!+$1%9nO8Q!+#N<Q!#J4%V!~Chm!#=Gc!v<8!tcanO8Q!'5:<!#TiH;f1Q41Q5y!#HxL43Q5{!zxO8f6Q8hQ8o!#Ti&!$?n$!#LxA1!#T&0!#Rw%o!$@9@;!#T#%!+Q7:!#T#<8!t-%q!#T#<S9rO8S9!+4}m!#T,-;!#T,,tO8S9u!$4\$9v!#SzNo!$?/=9!'O&9!#SQ5q!#SQ<S9wO8S9x!{$h!u_$y!$1G$9z!#SLF9N!yR;;f9!yR+!y::!#SL$!v?6!#F'=:f8Q4<Q5}!#Ds<4;f:f8!#;m6!sc,!#;m-!$Y5%!|u&S9{!#_:88Q4=!t|$!#Rr;:f8!#Qk&qQ65!$=;38!$=;88!#RrI<!#Rr+oQ63!t,2<!#Rr8<!#Rr7!t,7>!&GJ'1!#Rc:!sQ%!+2e34O2S9|!}>m4?!#S?%}!#;KK!#Ry/!ti%!+15y5O1Q!+0O%9~O!+0O/!+0Gz!tA$!+-[$:0!v1@4OQ18Q!+,p~!+,p17O1Q!+%6%:1O8Q!+$'|6O1Q!'~S%:2!u{&!'@a|S:3!{m,!#6S2!#8,$!'Hq,9!$-4h}!#@dK!#Vg/!#qW$!'HSg!{8$5!'HSr!zs$5!'HS@Q!'HB{!zV$!'Gtj!z9$5!'Gt~:S:4Q6AQ!&W{,>!#8%8>!&W{7!#8%6@f1!',C%!#7`15O2S:5!#4d|!+NT%:6!#L<c5!#H~1!#82~!#3r$!#82$:7!#8201AQ3_O1S:!#5=}!s<&!+A$,4O1Q!+@4$!tc%9!#8T~!#8TT8!u',U!vd2c!u',:!#8n~f7!tR85O1Q!+8`$!tR%;!#90{S:<Q!#8_'!|b+!#3s`6!#REc!|E5!#8zk!|$$!#8z,:!#6_h9!#8z~!#8zC:!#8zn;!#8z{S:=Q6AQ!'>e,@!#8r8!#8H+!#ui46O2S:!$Ez;D!#uiv!#3;2!#8n&?!#8nc8!#8n~!#8n29!#8n,@!#8n4RQ3N!#Xo%:A!tP}!#8u47!#8u1B!#8u~!#8uT;!#7I7!$J0,Q!#7u7!+Pc,!#z?+!#no'!+P=4!+P$'!+No@!vK$!+No%5Q4]O!#oF:!s$1S:CO!#oT@!t/'8O1Q!+NR&6Q4hO2O2S:D!#n>+!w+y:!w+88!#;O1E!#;O_S:F!#4M8Q!#},m!~t$!#;E`8!#;E}@!#;E1A!s|hB!#;E~!#;EC!{A0!sq38Q!z{6!t>aE!#;h_S:G!zD:!#aw=C!$$|S!#E<2!#:S&HO8S:I!ucM!sV$J!#c><:HfC!$%38Cf2Q:IQ:J!#x,=E!$%3;E!$%30i2G2a!'qZ$Gi2H3w'!s3%H!#c}6C!$%@@:I!$%@C:J!$%@HCf2!#=s;7O1O5S:K!~F<!sG&L!#>?~!#>?-8!#>?,M!#>?39@O1S:N!tI}!s<&!#>8,6!#>81O!#>8~!#>8T!#:2<!s3&Q!uA1!sR&!#>8,4!#>8m6!#>8,4!#>8NP!#>8I7!#>8,5!#>8'Q!#>8~!#DC1!w+-7!#>81RO!#RadS:S!#<DyM!#<D1N!s|hO!#<D~!#<DC!+KZA!y/6!t>aR!#Q-eS:TQ6AQ!$5#07O1fC!$5#DCf2Q:KQ:LQ!$4i43!$S]$!#Q#5G!#Q#~!#KE&!#7[&UO!#Nt59kf9!#Nt$V!tP}!s<&H!}m8!+zM&2zQ9kO!$#h&!}r,WO8S:X!u0$S:Y!#8'=!+z,%9kQ!+z$%2O2S:ZQ!+y{%!s4$[O3S:\!#8R~!#8R/=!#4L7;!#8R79!#8R77!#8Rm9!#8R,7!#8RN]!#8RI:!#8R,8!#8R'^!#8R~Q2Kf<!w+8:!#8R1_!#8RAS:`O8S:a!#3->Q!#OQnU!#8E1!$85g!|=%b!t#$S:c!#8K=!+=Y%9kQ:ZQ!|#%d!#8\z]!#8\A^!#8\q_!#8\AS:eO8S:f!xZ@!#Mg=F!#Mg_:!#7;,gO8S:h!uPM!sV$i!#Mg=gfF!#Mg8Ff2Q:hQ:i!#Mg=H!#Mg;H!#Mg2I2a5!vk$Ii2J3w'!s3%J!#Mg6F!#MgAh!#MgDi!#Mg/!#bN$|!$;7%:jQ!#<M9H!'c6-!#4$~!#:{0:!#:{7!$Jc%3O2S:!#;-6lO!#L,C!#;$%:!#;$'!ss$m!#;$&!s4$nO3!#:}~!#:}/>!#6w7<!#:}7:!#:}78!#:}m:!#:},8!#:}No!#:}I;!#:},9!#:}'p!#:}~!#?'@!#:}-qO8S:!,l}%:s!#5O4S:t!#G08Q!#:rnl!#K;D!#9n%:kQ:mQ!zm6!tZl!&]bA!x#6!t>a!wH$u!#<h%v!wH7w!wH:!#9`=Gf3Q:XQ:b!#8A=WfG!+8+8!sc,!#8A<I!#8A;I!$a75I!#84<!t;$YQ:c!#^54!#P{$!sJ'\Q:dQ:`Q:eQ6Ap,3Hsr!#?l'!u@$!#N%/4OQ4O!s_-!$[v,4O!+J`'!yY1!tj4Jf2!#5h~!#5h+?!}b8=!#5h7;!#5h79!#5hm;!#5h,9!#5hNxO8S:y!#5kG<!#5k,:!#5k'z!$k%':{O8S:|!#9w~!#9w6!#5q-}!#Ip;!#3~w!v[$~!#4%?!v=,;0O8S;!$YCg:}!#Ft;!#3h'!{g'!#3p5Kf3Q:yQ:~Q:{Q;!+2,7:xfK!#3p8!sc,!#3p<Mf1!yM,=O!,H_/2O2S;2O1!y^%;Q4\Q!s5%O2S;3!#4L6M!$eB=!sX$!wC;!su%!#5$+i2K3w'6!s3$K!#5/6!uR$|Q;!$\}-Df!ve;If1Q:rQ:u!#7W=qfI!$hb8!sc,!ve=K!#7W;K!#7W;!uN8!t;$sQ:v!#II&L1o!yQ%L01!yQ%D01!s^:tQ:w!#8fMaQ:f!sU%!$_VHF!%V-':j!#3Ax!#Ef,!#I1,!#n$,!#I1-|!#H~4;4!#H~K3|!#H~&1O2S;5!#H~&!s4$6!#H~~!#H~1!#Xw<!s3&Q!v$8!#:<,6!#:<m8!#:<,6!#:<M;7!#H~I9!#:9,7!#:9&;8!#H~~Q!$1i?!#:3,;9O!#nQPQ!#[l%j!#8yf;4!#HvK3|Q;5Q!ze6!#;vj!x=1!#7V58!#Hvp;9!#mAQ!#4fNEf1Q:FQ:G!#5r,!$'7$!$#QP!#so-:KQ:S!ur;!sO0LQ:T!$w8PB!$w8':>!{ty6!$+l+;:O!$@Ab6!$@A~!$@A27!#`6+;!$Ls&!tA&1AQ8vO1S;<!tI}!s<&!#:<,5O!$%$/;=O!$%$~!$%$S!#|z<!s3&Q!uA1!sR&!,iw@!#9U[5!#9U&!,gyA!vm,>!#9NI6!#9N&4iO2S;?!#9G~Q!$V%@!#9G,@O!$$rd!#9k:!+zZg!~]$5!$@&_6!$@&|;;!#qE0;!,X4g!}Y$!$&d~!$&d?!{81!sq38Q!zy6!t>a@!$&de!#<m8!sB$E!s+$!%4y;!}39!$w#&:<!u[<!$n[&:=O!%@<K!t=@2EQ:3!t=BIQ:4!%\LJ<f1Q4pQ64!sU-!%-a=:f8Q4rQ66!#>IN9f7Q9OQ9T!#`N%9!'o9$!%$5A!u{9!%,z<!$,C$;A!%Z{~!%Z{8<!#O&'S;!$U;&!#j$N!%,:4;A!%Ye~!|_$!$LI&!#gW8!+Gs58Q9rQ9wQ6!&pA&4|!%vs-8O4S;CQ!'N68!-p>&!%2`$!{EA1!#?&n!,7RBf!&3c81>f0!-<q8;D!#=a@1>f!-Re$;E!%Eq11!#;I9!%2n$!~-A1!#7[g!v2J!,9K2!+i59:O6O4S;F!v_<Q;F!#AU6!#9-?1>!,:s4!tN:;O6!&Z|0!w+:6!&r[2!zd~!zdz!|y2:O4S;G!w>>G!zx8H!zxE!t72;O4S;IO2S;J!w,3S;KO8S;L!{9~!{9G!}E1!yf5!}<F!y6-9!+J}$!'Uu7:!y3%f0!y2~!y2X;I!xx>I!xx8MO8S;N!x{R<O4O2S;O!#mw+PO8S;Q!#53>f0!xw~!xw1!uJ$R!xz@!u1-SO8S;T!y$>!#{{9;f9Q4yQ68!%@?=xf;f9!#kJ6!sc,!%@?/0!#BSB!s^$zQ69!#Av%!%,'6;f9!%,U%;K!vqkH!|jB!~s6U!%/S1;f9!%lJ89!%/SA!w7'=f1Q;NQ;RQ;PQ;S!w77;Mf=!#o[8!sc,!&3yA>f2!{T2=!{T%V!#ot6?!#s#>V!#s#>V!#s#/!#He=!u0$QQ;T!#HeH;f9Q;L!|wB;U!#`P?!#<dH8O6O4g02PaS;W!sG;6!-3w2!+T99!ss$Q!sn+!sB46!#KG81!#=<$Q!#=<~!#=<X!ukG9!#An$X!#7\=X!#AnA!#7V;!tNG:!#AnI!#=a%Q!#Et~!#Et|!w+&Y!w+>Y!#EtX;F!#EKI!'Pp98Q9sQ9x!#7r5J!sJ/uQ9y!%pi=t!%Rt>!sc%!#5J$!%R_<9vQ9z!tU$S;ZeQ;Z!#T}NSQ9U!#UZN8f6Q8nQ8p!s[O7f5Q8KQ8M!s[O6f4Q75Q77!s[O5f3Q6RQ6T!s[O!,-[,!,,o$!#W4&2<!,N6%;[!,,L@5!,,L$;\!se0!'Sw&!sj&]!'Sw@5!'Sw$;^!sj037!se'_!&{8@5!&{8$;`!s9&;_!&6~@5!&6~$;a!t=04!t=+b!%az@5!%az$;c!#7?9!#Z~<!,[[$;d!#Z~~!#Z~85!#Z~,e!#Z~7!s4iQ!#6q$!yc%56Q;[!,,G=!yJ%56Q;]!'TN=!y+%56Q;_!&|C=!xk%!sL&!&8e;!xa%56Q;b!%d7=;!$Zx9!#]{5d!#]{~2LtQ;e!#]{7!wtj!#30M3!#{S'6CQ!/Od-4!,:7$;fQ!/=b-4!~u&gQ!/4U-4!~G&hQ!-|--4!}v&iQ!-q@-4!}\&jQ!-W#-4!}3&kQ!-O3n!|9/4!|9-l!|9~!z986CQ!-FZ';fQ!-;o';gQ!-5T';hQ!-,I';iQ!-#g';jQ!,tz';kQ!,ozh;l!z>~!zL7i2M1!&2R$Mi2N2w'!s2$N!#>@61!#k%;!&Ho$:Q55!}<<!sI%;Q6?!$^9'!t/V!s/&=!-Qu%1=!-Qu+!zUZg01_5S;m!sN5g01HKS;nO5S;oQ1hO!$$n>!#S\%!/bh=!#:E-!u#_Q;oQ23O8Q24!#Dz%!#E&;S;!''\'!/[m&!/[Vb!tL$?!v%F!-ye_!#=i3!/Xzb!u,$!%/z@!sqP`O8Q!/NUB!s-&2!w\5q!uL'!/N3&2!y&gq!w\b!w;5u!tdfw!w;m}O8Q!/I8:!{i=r!uD&!/Hu'3!tZf3:!{ih!/FyPQ3=Q;o!,}1$!u9fC!w`l3]O8Q!/=EB!s-&5!wh5!#?U&!/<zk!tb$l!whn!td%oQ3pQ3q!wJ$O1S;tf1!wOh!/9iKQ!/9Fk!tF${!&6o?!wt'!s-$6!w|5u!v5&!/6t'4!w|f4;!|f~!|f$!#9rC!#=_-!xf';tf3!xYg!/34M!/2nt!tO$!/1i1!&$@b!sz$!//V?!$8e$g02RES;v!sF6;n!-Ap+8!$CesQ;o!#a]&!$I>1!s<&!%mB1!s3&Q!#Kf0!sR&!/-\B!$a;$Q;of0O2S;wO1S;x!se7Q4\Q!sE%y!sn,!/-E'Q4_!sD$Q!/,`:!tk'!#b~,!$CV'4O1Q;x!$U~$3Q;y!$W/IO!$D\H!/,Q'Q;o!$[9$z!$cn&4!uK$!s5$!#ct-!yvf!/'I&!%jet!#54%!-EW'!#5D<!,eG&!/&cL!/&Lb!uq$x!#5eF!#nsd!t:$~O8Q5!#B#;!#=c&S;|!t:e!-{d~!-{d1!u-$;!v`+!#QM:1!#Tx&!-{^kQ!#Pb$!sI1g01JoS;}O5S;~!#Pb$!$Gw<!xM%!-{5=!#^_/!tza~Q5?O8Q!-xf+!#Gw;<!td%!-xZmQ;~!#Pb$!v%DH!v%<!sG&!-w|~!-w|2!u,$!%Pg@!wFPPO8Q!-rMB!#Pb;<!#]h&!-rAk!uU$q!w\a!w;6u!tdfw!w;m`O8Q!-p3:!{i=2!uD&!-p#kQ;~!#Pb$!{ie!wTP!#Pb$~!#Pb/!u9_C!w`mlO8Q!-l^B!#Pb;<3!w_'k!whol!whn!td%!#Pb'~O1O1S<4!#Pb,!tx_!-l\L!-l>k!tF${O!&]Z>!#BDA<5!v5&!-kbkQ;~!#Pb$!|f~!#9rD1!#=_-!xf'<4!#Pb,!uU_!-k_L!-kAt!tO$!-k?q!sz$!-k=EQ!#P]$!sA2;}!#P]<!$bidQ;~!#P]~!#P]8~f0O2S<6O1S<7!#P]:!sE%8!#P]9<6!#P]]<7!#P]&<8!#P]U!w13!#P]8~f1O2S<9!#P]/!s5%!#P]5!yq_!-o6~!-o60!#5?<:!|:'!-o&~!-o&/!uq$x!#5`F!$<LdQ;~Q6;O8Q!-l|-!#=^8S<;!t:e!-lw~!-lw7!#za&i2O2w!$Mc$Oi2P2E!s2%Pg00YdS<<!{[/!u\%!#S;2!#zw4>f1!-lj$<=Q!#wf'!+8z$:O2S<>Q!#sF'!s<%nO2S<?Q!#oO'!s<$35O2S<@Q;s!s<0jO2S<AQ!#f;'!$CK$!sR$BQ;{!s<0tO2S<CQ!#UFf!#3^$!$'|-1!$'|+<DO!#Uc~!#Uc^<=Q!#RM'<>Q!#M{'<?Q!#Iz'<@Q!#ED'<AQ!#@R'<BQ!~E+<CQ!{Ng!vH$!{N~!{N6O5eQ!{-0g02S\S<E!xeEnf0O8Q!sP%!uPA}f0!t8$i2Q3sub!tJ$Qo").
Qed.
  Lemma dsl_vopD_R : RSD (dsl_vopD get1 set1 tgt1) (dsl_vopD get2 set2 tgt2).
  Proof.
    unfold dsl_vopD. intros E w; tcbn.
    rchain_with ltac:(idtac; lazymatch goal with
                      | |- RSDat _ _ (dsl_snapD _ _ _) (dsl_snapD _ _ _) _ => apply dsl_snapD_R
                      | |- RSDat _ _ (vop_checkD _ _ _ _) (vop_checkD _ _ _ _) _ => apply vop_checkD_R
                      | |- _ => ratom_vm end).
  Qed.

  Lemma unreached_loopD_R fuel : forall n, RSD (@unreached_loopD S1 P1 T H fuel n) (@unreached_loopD S2 P2 T H fuel n).
  Proof.
    induction fuel as [|fuel IH]; intros n E w; cbn [unreached_loopD]; apply RSDat_getD_bind; autorewrite with rdmap.
    - destruct (d_pc w <? zlength (d_prog w)); [apply RSDat_unr| apply RSDat_ret].
    - destruct (d_pc w <? zlength (d_prog w)); [| apply RSDat_ret].
      eapply RSDat_bind_eq; [apply unreached_stepD_R|]. intros w' hit. apply IH.
  Qed.
  Lemma dsl_unreachedD_R : RSD (dsl_unreachedD get1 set1 tgt1) (dsl_unreachedD get2 set2 tgt2).
  Proof.
    ltac2:(KReplay.run1z_chk (kr_t_RSimD ()) [] "#$X0p%1p%2p%3p'2g0000S10g000PS11Q11p,2P!s'$2O2S12g0010S13O2S14O1S15g001NS16Q12p,1Tp,1HO3S17g00jeS18!s;'g00@5S19Q19f1f0Q16!t%&!sZ,:g005HS1;g01boS1<p,2S1!sM0Q19O5S1=g005hS1>g02U0S1?Q13g00:gS1@!sV0f0O4S1AO2g007RS1B!sD4O2S1Cg01IaS1D!t?8g00FiS1EO6S1Fg00lBS1G!sP73!sS$2V=S1H!sF5g02WVS1I!sN$!t`%9?S1JO6S1K!s;$;Q1=g01d<f0Q1JO2S1LQ1FQ!t;99!t;%X6S1M!sF7:g02YGS1N!tS3ZYS1O!s;3[kS1P!v:2g00=DS1Qg02]<S1R!vw6Sf1O2O5Q!sK$^LS1T!sK6U!sK%g011RS1VO5i201dpB0120O5S1W!uC$!u[8:!u[$1]fS1X!sF5O4S1Y!u`$0mRS1Z!sH5p,4get1p,4s!s,$2Ltg00nfS1[!yH%oCS1\g010RS1]g0113S1^Q1Vg0122S1_Q1VQ1_Q!s/&VQ1_O8S1`Q1]Q1^!s@'!sC+!sI+!sF4_!sF6!sl+V!t4-!t71a!so1V!so4S1b!t:7!u-,O8S1c!t7-!sl:d!sl-!s@,!sI0e!sI1!uKF!ut5!sL'a!v_7_!sr<_!tC7!tc$f!sI$!uW%e!u]4!u@/_O8g012RS1gO2S1hO2!s$F1S1iQ!yB&15WS1jf2O1!s8%Q1\!tK-!v62!uB4!w#%f!tq-V!uH7!un-bQ!ts41S1k!tK'jg02_]S1l!#5$4!toA!tr2!zl-!wy2!sF=V!sF9_!t14!sF'g!u;/g01BE!}5%=ag01BeS1mg01CJQ1mg00>?O1!s$%g01CoQ13O1O3O3S1n!s,%o!s,%pO8!#3K%8pB0000O8n010!s#$20001S1qi211n!sL$1S1r!sG3!se%S1s!#:+%!#:`/tQ1;Q!#9z$2!sC0!#9z%uQ1>Q1?!w/$@!sG0!#5M$vO2Q!#9f$!s?0O2S1wQ!#9a$!s~4Q!#9\$x!#5e%!sF33!sI$H!sA7!#9M$!tB$JO6S1y!#9H&uQ1LQ!sx<9!s%$M!sA7tQ!#92$!s9-O!s62P!uT2Q1QQ!#8v$!v&2z!#8v'Q1T!sF6{!sF'VO5!#8g+|!#8g+!tk69Q!#8b$!sA1O4S1}!sF$Z!sC5!#8]$2!#8]$2p,2Lt!|9'i!|f+!~@/!||,Q!|w%!x911Q!zQ'~!s,$!zI&!zQ?2!z3%1S22!zL:23g00XSS24!wm-O3S25g00GIS26!t`$B!#BO,!vc$27!|b%W@S28!xP1f2f1!#?E$!zr3!#>B,0GgS29!s|$!s>1I3!s8&!#D3$2:f1O6S2;O4S2<O2S2=f0O2!#@8<!zt-!sA3!zt$2<!zt&Q1rO8S2>!v51!{+'!|{:Q!u&+2!u&-K0!u&1?!u&%@O4S2AO2S2B!}R3Q2@O4O2Q!}3\2A!u='22O8S2C!u=225O9i221z!xV$2Q!x6%!w|$Q!wwA2=!x]21O4S2D!w:%!vM=2B!w^%xQ!tZ8!tU-0Q13O1Q1@!yj4E!sC+!yjF!t=$2DO2S2F!x}\f0O2S2G!y#,!uU=!t:$!uV<i231l!u[$3!u[/!uIQ!v22!w?$H!u\&!{X^HO2S2I!#7Q$2J!{^&K!u`82F!zQW!v_'!#3l4!xj,3!u\,2EO2Q27O2!tC$;!v853f!sA%=f0!um]!vj12O4O2S2L!xXAf0!uuXL!uu@f0g01SAS2M!u]-!xl%EO6!y-:!wN$25O9eg01M[S2N!tX3!sO%2J!tb:!x^'OQ1rQ22Q25g02a0!s?%f2f1O4!tI03Q13!sx'2OQ!#8^-3O3O9eQ17!sL$L!w|;6f3!w|E!#>A,!#N=5!#PM0Q!#PH1Q!#PC3Q1QQ1Sf3!#>,'U!s2'!#=q,!t@$!#OW;Q1Y!s/$!#O6H!#=W54O1Q!#DS$!#<}&S2PO8S2Q!#='8!z$E!#A]uz!vB-{!vB@!#A28!#@sa!vB$~!vB1RO8S2S!vB:!|F%Q!|A15f2!|A:!s@$!|A,Q!|</9!sJ/!z7r2!z7-2!vs2S2TO5S2U!x8t!tC,{!tC6VO5S2W!{Z~Q1jf3!{Z4!#EY&S2X!yb~!tJ+~!tJ9YQ25Q26Q1:Q!#E34Q2:Q1P!#8c/!#Ja+!sL-!s_7f2O6S2ZO4S2[f1O2S2\O5O6!#^7$bSS2]!vi'S2p,5step1!s-&2g02c[S2^Q2^p,4Phi1!s,%2Q11!v/$:O2S2_!s4'tO2S2`g02ddS2a!tz+6f3O4S2bg00PTS2c!t>$Q2_g008_S2d!sp%Q1E!{3C!y^&T!ulG3O6S2eO4f2O2S2f!z%&O4O3Q!tP%2Q2`Q!tK&t!tK,!{;L!#Gv5Q2?!tF%g!#OG5Q2g!t\'h!#OH7!sG-i!t}-g02f4S2j!tV,!#:Q$Q25O6S2kO>!ya%!yS$t!td9!yS=!uEC!yS$lO4S2m!yS%n!yS%tQ!yN?Q!yI72_!w8$bQ!xp,Q!xkN!{}H3!{}8!xu&O!vO$oQ!x|gf0Q!wl0Q!wO23Q1T!#CK1S2pQ13!vV~!vV;oQ1Qf0!yp%q!{of!yyG3Q2h!w6%r!vG;!#O@'!v5~!v5C!wl23!}7's!vEgrQ!w52!up31R!y94t!v&~!v&>!|iH2qO5S2uO6Q!v>ls!y0A!v+~!v+d1Q!x-2!yS&O5S2v!vBl!|y8!wJ7!vZ1!#?';O!u$-!#8d62t!#b@$S2w!s5$p!#8D$xO5S2yO6S2z!t'$!wY~p!#>#%!vXyv!vX=!#<0@!ut%{!#;@~!#;@'!x&G2v!u>$S2|O6!vKS!v}0!uu1!yO<N!tK0y!sg$S2}O6!x~wf0!xiO!ww:!v71!xTJ}!#@ky!vtH|!t~%6!us>!v8'!uE+g02gD!{l,!#Py&Q2}g00@UQ11!s%$3Q15O2S2~Q10Q11g00Q]Q14O2O1S30O2S31Q2dQ2~Q30!t>$3Q15g00R;S32!#3+/O4g00SJS33!s=2!s?$TZS34!s?4S35O2g00IPS36Q!t97Q!t40Q2}O4Q!t00!s9$O4Q!t+0!s;+5O3S37eQ!s&$6Q31g00UkS38!sP/3Q!s6,f2O3O3eO8!yd5{!wL$g02h\S3!~j:Q1VO7O6!}p5z!sc$Q3!x]8!s^-!#4\HwO6Q2x!t[$j2S3:!sK9Q2x!s{-!#3MB!s{+Q!sv+!sF2!sv'2mg02kHS3;!tF6f2O6O6Q2[Q!sE+!sm/!sE&1!#LQ2lO4g02l\S3<!s{=1!#OH2ZO4Q!sW+!t57!#NY2lQ2n!vU$n1S3=!t88Q2n!vT%P!t;3Q2\O5Q!s]+!t>1Q2\!v;%!#3$Y!#Ru+5f2O4!#Zv82TQ2ZO6!#Yv82VQ2lO6Q!#Oy35Q25O6O>e!#\T82UQ2WQ25O9S3>eQ3>!#dF$9Q1!sT37f1Q2PQ2R!#W:&3Q1l!~3/1O4S3!#j/$!sb38f2!#bpb!#yI2f0!#y7'O3O3S3@O8!#``b!#zUB!zh$!tE0O8!#rl23Q!uz~!uz2!wG22!tk5!v/K!v\$!u@,g01O6!sV,!#]O=!ta43?!tR0f7f1O6!vg5@O4S3Ag02oFS3B!}B71!}{%!$0p0Q2;O4S3CQ!sZ+!}?0!sZ%2!zy7!#aSa!u^5C!w2[!t0LA!z%7eO:!uW92QQ2S!sI%i242a0!x9$4i253w'!s3%5O>!#h:9!#oB<2UQ2XO8!#lI>2WQ2Y!tm'i261bn0112601!$&y&212!w]64f1Q1qQ21!s`'71a!tv$7i282w'!s2$8!u&72f1Q2K!#u/>2OQ22!tb'!t]8!$%@DQ2?f0O6S3DO4S3Eg00KMS3F!sM:O6!$+D2!#<Z8!sy%GO4S3HQ!st+!sH3O6!$&A3!tU%Ig00L`S3J!tU>!$H60Q!t;%KQ!sZ+!t;6!w%41f0!#}d23HO2Q3K!#}R^!si$!$$'C!t=&EO2Q3I!$,+^!si$!#zj>!|\8!uq$!#n'@s!{x<!#m&&2!}g+!t/X:!wC'C!w3C!$L++Q!$KxBQ1!#pWjg01_5S3L!sN5g01HKS3MO5Q!$>bD!sD$1!$718O8S3N!#q/E!yK%w!y;C!$=%O!$;BC!#rRIQ!v@%!sI1g01JoS3OO5Q!$:QD!v@CP!#6:&91w!s<$9i2:1E!s1$:g00YdS3Q!uU/3NQ3PO5eQ!s=0g030]S3R!xfCQ3MO7Q!sN%!uoAOO7O5eo").
Qed.

  (** J3 (e) (d): one frame, from a D-state where a library step may run ([PRE1]): the frame's own prefix (header, budget,
      step count) keeps the blocks and the handles, so [PRE1] still holds at the library step *)
  Lemma frame_iterD_RP E w : PRE1 (dmap fst w) -> RSDat E w (frame_iterD get1 set1 tgt1) (frame_iterD get2 set2 tgt2) eqA.
  Proof.
    intros HP. unfold frame_iterD. tcbn.
    eapply RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ PRE1 (dmap fst w')).
    { unfold frame_hdrD. eapply (RSDat_pureG_P _ _ _ _ (@frame_hdrD unit (P1 * P2) T H)); [reflexivity| rp_side| rp_side| rb_side|].
      cbv beta. eapply PRE1_keep; [| | exact HP]; destruct (hdrZ (d_prog w) (d_pc w)) as [[? ?] ?]; reflexivity. }
    intros w1 raw1 raw2 [<- HP1].
    eapply RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ PRE1 (dmap fst w')).
    { apply (RSDat_modify_P E w1 _ _ (sd_budget (sd_nbits w1 0) (d_budget w1 + 1))); [rext_side| rext_side| rb_side|].
      cbv beta. eapply PRE1_keep; [| | exact HP1]; reflexivity. }
    intros w2 u1 u2 [_ HP2].
    eapply RSDat_bind_eq; [| intros w5 u5; ropen].
    destruct (raw1 =? DSL_OP_VM).
    - apply dsl_vopD_R.
    - eapply RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ PRE1 (dmap fst w')).
      { apply (RSDat_modify_P E w2 _ _ (sd_steps w2 (d_steps w2 + 1))); [rext_side| rext_side| rb_side|].
        cbv beta. eapply PRE1_keep; [| | exact HP2]; reflexivity. }
      intros w3 u3 u4 [_ HP3]. cbv zeta.
      eapply RSDat_bind_eq; [apply Hst; [apply N.mod_upper_bound; exact Hops| exact HP3]| intros w4 r; apply accountD_R].
  Qed.

  (** the frame loop with side 1's frame invariant [IF]: [IF] gives [PRE1] at every frame, and side 1's own logic keeps
      [IF] across a frame (the conjunction, RSDatI_bind_conj) *)
  Lemma run_framesD_RI (IF : dstate P1 T H -> S1 -> Model -> Prop)
      (Hpre : forall d s mo, IF d s mo -> PRE1 d)
      (Hfr : forall d s mo, IF d s mo -> loop_live d = true ->
               PATHS1 (frame_iterD get1 set1 tgt1) d s mo (fun _ d' s' mo' => IF d' s' mo')) fuel :
    forall E w, RSDatI IF E w (run_framesD get1 set1 tgt1 fuel) (run_framesD get2 set2 tgt2 fuel) eqA.
  Proof.
    induction fuel as [|fuel IH]; intros E w; cbn [run_framesD]; apply RSDatI_getD_bind; autorewrite with rdmap.
    - destruct (loop_live w); apply RSDatI_of; [apply RSDat_unr| apply RSDat_ret].
    - destruct (loop_live w) eqn:HL; [| apply RSDatI_of; apply RSDat_ret].
      apply (RSDatI_pure _ _ _ _ _ _ (PRE1 (dmap fst w))); [intros s1 mo1 HI; exact (Hpre _ _ _ HI)| intros HP].
      eapply RSDatI_bind_conj; [apply RSDatI_of; exact (frame_iterD_RP E w HP)| | intros w' u1 u2 _; apply IH].
      intros s1 mo1 HI. apply Hfr; [exact HI|]. rewrite loop_live_dmap. exact HL.
  Qed.

  Lemma clear_kindD_R k : RSD (clear_kindD tgt1 k) (clear_kindD tgt2 k).
  Proof.
    unfold clear_kindD. intros E w; tcbn.
    eapply RSDat_bind_eq; [| intros; apply RSDat_ret].
    apply mrep_R. intros i. rsolve_vm.
  Qed.
  Lemma clear_kinds_descD_R k : RSD (clear_kinds_descD tgt1 k) (clear_kinds_descD tgt2 k).
  Proof.
    induction k as [|k IH]; intros E w; cbn [clear_kinds_descD]; [apply RSDat_ret|].
    eapply RSDat_bind_eq; [apply clear_kindD_R|]. intros w' ?. apply IH.
  Qed.
  Lemma teardownD_R : RSD (teardownD tgt1) (teardownD tgt2).
  Proof.
    unfold teardownD. intros E w; tcbn.
    eapply RSDat_bind_eq; [apply clear_kinds_descD_R|]. intros w' ?.
    eapply RSDat_bind_eq; [| intros; apply RSDat_ret].
    apply mrep_R. intros i. apply (dsl_hclear_R kl1 kl2 Hkl).
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** arena release (free PAIRS, the D-state still listing the chain) followed by the summary (which empties it) *)
  Lemma free_blocksD_R E w : forall (A : list (P1 * P2 * Z)) (Xrest : list (P1 * P2 * Z)),
    rsim (RX (A ++ Xrest))
         (free_blocksD free1 (map (fun b => (fst (fst b), snd b)) A) (dmap fst w))
         (free_blocksD free2 (map (fun b => (snd (fst b), snd b)) A) (dmap snd w))
         (fun r1 r2 s1 mo1 s2 mo2 => snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RX Xrest s1 mo1 s2 mo2).
  Proof.
    induction A as [|[[p q] n] A IH]; intros Xrest; cbn [free_blocksD map fst snd app].
    - apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbnp. auto.
    - unfold bindD at 1. unfold bindD at 1. unfold liftP.
      eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 => snd r1 = dmap fst w /\ snd r2 = dmap snd w /\ RX (A ++ Xrest) s1 mo1 s2 mo2).
      + eapply rsim_bind; [apply HF|]. intros [] []. apply rsim_ret. intros s1 mo1 s2 mo2 HR. cbnp. auto.
      + intros [[] d1] [[] d2]. cbnp. apply rsim_pure. intros ->. apply rsim_pure. intros ->. apply IH.
  Qed.

  (** the witness after "arena := NULL; live := 0" and the summary line consed *)
  Definition wsummary rep w : W :=
    let w1 := sd_live (sd_arena w []) 0 in sd_out w1 (summary_lineD tgtW rep w1 :: d_out w1).

  Lemma emitD_Rx E w bs : RSDat E w (emitD get1 set1 bs) (emitD get2 set2 bs) (fun w' a b => w' = w /\ a = b).
  Proof.
    unfold emitD. apply RSDat_liftP.
    eapply rsim_post; [apply (stdout_fwritex_sim step1 step2 Phi1 Phi2 sub1 same1 io1 sub2 same2 io2 get1 set1 get2 set2
                               (RW E w) (RW_get E w) (RW_set E w))|].
    intros [] [] ? ? ? ? [_ HR]. auto.
  Qed.

  Lemma release_summary_R {B1 B2} E w rep (K1 : unit -> MD1 B1) (K2 : unit -> MD2 B2) QB :
    (forall w', d_arena w' = [] -> RSDat E w' (K1 tt) (K2 tt) QB) ->
    RSDat E w (bindD (arena_releaseD free1) (fun _ => bindD (summaryD get1 set1 tgt1 rep) K1))
              (bindD (arena_releaseD free2) (fun _ => bindD (summaryD get2 set2 tgt2 rep) K2)) QB.
  Proof.
    intros HK. unfold RSDat. unfold bindD at 1. unfold bindD at 2.
    eapply rsim_bind with (Q1 := fun r1 r2 s1 mo1 s2 mo2 => snd r1 = dmap fst w /\ snd r2 = dmap snd w /\
                                   (RX (map snd (d_blocks w) ++ E) s1 mo1 s2 mo2 /\ CAP 0 [] (d_blocks w) E)).
    - apply (rsim_extm _ _ (free_blocksD free1 (map (fun b => (fst (fst b), snd b)) (d_arena w)) (dmap fst w))
                         _ (free_blocksD free2 (map (fun b => (snd (fst b), snd b)) (d_arena w)) (dmap snd w)));
        [intros s; reflexivity| intros s; reflexivity|].
      (* J3 (e): CAP after the release (CAP_release) *)
      eapply rsim_pre; [| intros s1 mo1 s2 mo2 [HR HC]; exact (conj HC HR)].
      apply rsim_pure. intros HC.
      eapply rsim_post; [eapply rsim_pre; [apply (free_blocksD_R E w (d_arena w) (map snd (d_blocks w) ++ E))|]|].
      + intros s1 mo1 s2 mo2 HR. unfold wblocks in HR. rewrite <- app_assoc in HR. exact HR.
      + intros r1 r2 s1 mo1 s2 mo2 (H1 & H2 & HR). split; [exact H1|]. split; [exact H2|].
        split; [exact HR| exact (CL.(cl_CAP_release) _ _ _ _ HC)].
    - intros [[] d1] [[] d2]. cbnp. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
      (* "arena := NULL; live := 0", read V, cons the line: the D-state catches up with the relation; then emit, then K *)
      apply (rsim_extm _ _ (bindD (emitD get1 set1 (summary_lineD tgtW rep (sd_live (sd_arena w []) 0))) K1 (dmap fst (wsummary rep w)))
                         _ (bindD (emitD get2 set2 (summary_lineD tgtW rep (sd_live (sd_arena w []) 0))) K2 (dmap snd (wsummary rep w))));
        [intros s; reflexivity| intros s; reflexivity|].
      change (RSDat E (wsummary rep w) (bindD (emitD get1 set1 (summary_lineD tgtW rep (sd_live (sd_arena w []) 0))) K1)
                                      (bindD (emitD get2 set2 (summary_lineD tgtW rep (sd_live (sd_arena w []) 0))) K2) QB).
      eapply RSDat_bind; [apply emitD_Rx|]. intros w' [] [] [-> _]. apply HK. reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (** *** the repeat: re-initialisation (needs the chain EMPTY: the witness forgets it), body, the repeat loop, target_run *)
  Lemma rinitD_R E w config payload repeats terse step_max : d_arena w = [] ->
    RSDat E w (rinitD tgt1 config payload repeats terse step_max) (rinitD tgt2 config payload repeats terse step_max) eqA.
  Proof.
    intros HA. unfold rinitD. tcbn. apply RSDat_getD_bind.
    eapply RSDat_bind_eq; [| intros; apply Hb].
    eapply (RSDat_put_gen E w _ _ (fresh_dstate tgtW config payload repeats terse step_max (d_out w) (d_sched32 w) (d_alloc_n w) (d_arena_calls w) (d_blocks w) (d_t w)));
      [reflexivity| reflexivity|].
    (* J3 (e): live := 0 on an empty chain (CAP_release) *)
    intros s1 mo1 s2 mo2 [HR HC]. unfold wblocks in HR. rewrite HA in HR, HC.
    split; [exact HR| exact (CL.(cl_CAP_release) _ _ _ _ HC)].
  Qed.

  (** the repeat body from side 1's repeat-body invariant [IR] (which gives the frame invariant at the frames' entry) *)
  Lemma rbodyD_RI (IF IR : dstate P1 T H -> S1 -> Model -> Prop)
      (Hpre : forall d s mo, IF d s mo -> PRE1 d)
      (Hfr : forall d s mo, IF d s mo -> loop_live d = true ->
               PATHS1 (frame_iterD get1 set1 tgt1) d s mo (fun _ d' s' mo' => IF d' s' mo'))
      (Hentry : forall d s mo, IR d s mo -> IF d s mo) E w rep :
    RSDatI IR E w (rbodyD free1 get1 set1 tgt1 rep) (rbodyD free2 get2 set2 tgt2 rep) (fun w' r1 r2 => r1 = r2 /\ d_arena w' = []).
  Proof.
    unfold rbodyD. tcbn. apply RSDatI_getD_bind. autorewrite with rdmap.
    eapply RSDatI_bind_drop; [eapply RSDatI_weaken; [exact Hentry| apply (run_framesD_RI IF Hpre Hfr)]|]. intros w1 u1 u2 _.
    eapply RSDat_bind_eq; [apply dsl_unreachedD_R|]. intros w2 ?.
    eapply RSDat_bind_eq; [apply teardownD_R|]. intros w3 ?.
    eapply RSDat_bind_eq; [apply He|]. intros w4 ?.
    apply release_summary_R. intros w5 HA. apply RSDat_getD_bind. autorewrite with rdmap. apply RSDat_retg. split; [reflexivity| exact HA].
  Qed.

  (** the repeat parameters target_run derives from config[0] *)
  Definition rp_repeats (config : list Z) : Z := 1 + nth 0%nat config 0 mod 4.
  Definition rp_terse (config : list Z) : bool := Z.testbit (nth 0%nat config 0) 2.
  Definition rp_step_max (config : list Z) : Z := Z.shiftl (Z.of_N (DSL_STEPS Lt)) (2 * ((nth 0%nat config 0 / 8) mod 4)).

  (** THE SIDE-1 INVARIANT'S LAWS, one record (          FIT       , condition (i)): [IK k] at a repeat head with [k]
      repeats left, [IR k] after that head's re-initialisation, [IF] at every frame. Each law is a fact of every side-1
      path of one step (PATHS1), so it is discharged by side 1's own logic (the spine's rinitD_G / frame_iterD_G /
      rbodyD_G through EquivD.mspecP_glob_tpath); [il_pre] gives the library step its room and streams *)
  Record Inv1Laws (config payload : list Z) (IK IR : nat -> dstate P1 T H -> S1 -> Model -> Prop)
      (IF : dstate P1 T H -> S1 -> Model -> Prop) : Prop := mkInv1Laws {
    il_pre : forall d s mo, IF d s mo -> PRE1 d;
    il_frame : forall d s mo, IF d s mo -> loop_live d = true ->
      PATHS1 (frame_iterD get1 set1 tgt1) d s mo (fun _ d' s' mo' => IF d' s' mo');
    il_entry : forall k d s mo, IR k d s mo -> IF d s mo;
    il_init : forall k d s mo, IK (S k) d s mo ->
      PATHS1 (rinitD tgt1 config payload (rp_repeats config) (rp_terse config) (rp_step_max config)) d s mo
             (fun _ d' s' mo' => IR k d' s' mo');
    il_body : forall k rep d s mo, IR k d s mo ->
      PATHS1 (rbodyD free1 get1 set1 tgt1 rep) d s mo (fun _ d' s' mo' => IK k d' s' mo')
  }.

  Lemma run_repeatsD_RI config payload IK IR IF (IL : Inv1Laws config payload IK IR IF) k :
    forall rep status any_failed E w, d_arena w = [] ->
    RSDatI (IK k) E w
      (run_repeatsD free1 get1 set1 tgt1 k rep config payload (rp_repeats config) (rp_terse config) (rp_step_max config) status any_failed)
      (run_repeatsD free2 get2 set2 tgt2 k rep config payload (rp_repeats config) (rp_terse config) (rp_step_max config) status any_failed) eqA.
  Proof.
    destruct IL as [Hpre Hfr Hentry Hinit Hbody].
    induction k as [|k IH]; intros rep status any_failed E w HA; cbn [run_repeatsD].
    - apply RSDatI_of. apply RSDat_ret.
    - eapply RSDatI_bind_conj; [apply RSDatI_of; apply rinitD_R; exact HA| intros s1 mo1 HI; exact (Hinit k _ _ _ HI)|].
      intros w1 u1 u2 _.
      eapply RSDatI_bind_conj; [apply (rbodyD_RI IF (IR k) Hpre Hfr (Hentry k))| intros s1 mo1 HI; exact (Hbody k rep _ _ _ HI)|].
      intros w2 [f1 s1'] [f2 s2'] [E12 HA2]. injection E12 as <- <-. cbv beta iota. apply IH. exact HA2.
  Qed.

  (** THE D-LEVEL THEOREM: target_run in lockstep from the caller's pairs [E] and side 1's invariant at entry; the VM's
      leftover pairs (library leaks, if any) join them *)
  Theorem target_runD_RI E bitmap config payload IK IR IF (IL : Inv1Laws config payload IK IR IF) : CAP 0 [] [] E ->
    rsim (fun s1 mo1 s2 mo2 => RX E s1 mo1 s2 mo2 /\ IK (Z.to_nat (rp_repeats config)) (init_dstate tgt1 bitmap config payload) s1 mo1)
         (target_runD free1 get1 set1 tgt1 bitmap config payload) (target_runD free2 get2 set2 tgt2 bitmap config payload)
         (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RX (X ++ E) s1 mo1 s2 mo2).
  Proof.
    intros HC0. unfold target_runD. tcbn. set (w0 := init_dstate tgtW bitmap config payload).
    change (init_dstate tgt1 bitmap config payload) with (dmap fst w0). change (init_dstate tgt2 bitmap config payload) with (dmap snd w0).
    eapply rsim_bind.
    - eapply rsim_pre; [apply (run_repeatsD_RI config payload IK IR IF IL _ _ _ _ E w0); reflexivity|].
      intros s1 mo1 s2 mo2 [HR HI]. split; [split; [exact HR| exact HC0]| exact HI].
    - intros [r1 d1] [r2 d2]. unfold QW. cbnp. apply rsim_exI. intros w'. apply rsim_pure. intros <-. apply rsim_pure. intros ->. apply rsim_pure. intros ->.
      apply rsim_ret. intros s1 mo1 s2 mo2 HR. split; [reflexivity|]. exists (wblocks w'). exact (proj1 HR).
  Qed.
End VMR.




(* ===================================================================== *)
(** ** DslZlibD in lockstep: op 27 concrete, the library arms and destructors as hypotheses of the judgement *)
(* ===================================================================== *)
Section Zlib.
  Variables (zstep1 : N -> MD S1 P1 zt zobj Z) (zstep2 : N -> MD S2 P2 zt zobj Z).
  Variables (zkd1 : zstrm -> deflate_state -> MD S1 P1 zt zobj unit) (zkd2 : zstrm -> deflate_state -> MD S2 P2 zt zobj unit).
  Variables (zki1 : zstrm -> inflate_state -> MD S1 P1 zt zobj unit) (zki2 : zstrm -> inflate_state -> MD S2 P2 zt zobj unit).
  Variables (zser_def : zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z).
  (** THE PREMISES M2 DISCHARGES (with the rules of this file): every library arm and both destructors run in lockstep with themselves *)
  (** J3 (e) (c) / (d): THE ARM INTERFACE FIELD — from room for ARM_ROOM library grants and sound streams (OKH) *)
  Hypothesis HA : forall k, (k < 28)%N -> k <> 27%N ->
    forall E w, LROOM (length (d_blocks w)) ARM_ROOM -> OKH (d_h w) -> RSDat E w (zstep1 k) (zstep2 k) eqA.
  Hypothesis HKd : forall z ds, RSD (zkd1 z ds) (zkd2 z ds).
  Hypothesis HKi : forall z st, RSD (zki1 z st) (zki2 z st).

  Lemma Lz_req : Z.of_N (DSL_ARENA_HDR Lz) + Z.of_N (DSL_BUF_MAX Lz) <= REQMAXD.
  Proof. cbv. discriminate. Qed.
  Lemma ops28 : 28%N <> 0%N.  Proof. discriminate. Qed.

  #[local] Abbreviation KILL1 := (z_killD zkd1 zki1).
  #[local] Abbreviation KILL2 := (z_killD zkd2 zki2).

  Lemma z_killD_R kind p n : RSD (z_killD zkd1 zki1 kind p n) (z_killD zkd2 zki2 kind p n).
  Proof. unfold z_killD. destruct p as [[bs|bs|z ds|z st]|]; first [apply HKd| apply HKi| apply RSD_ret']. Qed.
  (**            (set-15, patches 13x / 14x / 17x): the driver's refusal in lockstep. Both sides flush stdout and exit
      with the same code ([HXmodels] for the exit node) *)
  Lemma refuseD_R {A1 A2} E w (QA : _ -> A1 -> A2 -> Prop) :
    RSDat E w (@refuseD S1 P1 get1 set1 A1) (@refuseD S2 P2 get2 set2 A2) QA.
  Proof.
    unfold refuseD. eapply RSDat_bind with (QA := fun _ (_ _ : Empty_set) => False); [| intros w' []].
    apply RSDat_liftP. unfold Driver.exit_model. eapply rsim_bind.
    - cbn [Driver.io_exit Driver.io_S].
      exact (stdout_exit_flush_sim step1 step2 Phi1 Phi2 sub1 same1 io1 sub2 same2 io2 get1 set1 get2 set2
               (RW E w) (RW_get E w) (RW_set E w)).
    - intros ? ?. apply rsim_pure. intros _.
      exact (exit_node_sim step1 step2 Phi1 Phi2 sub1 sub2 (fun _ => True) (fun _ => True) (RW E w)
               (fun s1 mo1 s2 mo2 HR => conj I (conj I (HXmodels _ _ _ _ _ (proj1 HR)))) _ _).
  Qed.

  Lemma z_serD_R kind p n :
    RSD (z_serD (St:=S1) (ptr:=P1) get1 set1 zser_def zser_inf kind p n) (z_serD (St:=S2) (ptr:=P2) get2 set2 zser_def zser_inf kind p n).
  Proof.
    unfold z_serD. destruct p as [[bs|bs|z ds|z st]|]; [rsolve_with ratom_prim| rsolve_with ratom_prim| | rsolve_with ratom_prim| rsolve_with ratom_prim].
    destruct (dslp_win13 ds); [intros E w; apply refuseD_R| rsolve_with ratom_prim].   (* patch 13x *)
  Qed.
  Lemma z_beginD_R : RSD (z_beginD malloc1) (z_beginD malloc2).
  Proof. unfold z_beginD. rsolve_with ltac:(ratom_arena Lz Lz_req (@eq_refl _ Lz)). Qed.
  Lemma z_endD_R : RSD (z_endD (St:=S1) (ptr:=P1)) (z_endD (St:=S2) (ptr:=P2)).
  Proof. unfold z_endD. apply tput_R. Qed.

  Ltac ratom_z :=
    idtac;
    lazymatch goal with
    | |- RSDat _ _ (znote _ _ _) (znote _ _ _) _ => unfold znote; apply dsl_note_R
    | |- RSDat _ _ (zreport _ _ _ _ _) (zreport _ _ _ _ _) _ => unfold zreport; apply dsl_report_R
    | |- RSDat _ _ (dsl_dup _ _ _ _) (dsl_dup _ _ _ _) _ => apply (dsl_dup_R Lz Lz_req eq_refl)
    | |- RSDat _ _ (dsl_buf _ _ _) (dsl_buf _ _ _) _ => apply (dsl_buf_R Lz Lz_req eq_refl)
    | |- RSDat _ _ (dsl_cstr _ _ _) (dsl_cstr _ _ _) _ => apply (dsl_cstr_R Lz Lz_req eq_refl)
    | |- RSDat _ _ (dsl_hput _ _ _ _ _) (dsl_hput _ _ _ _ _) _ => apply (dsl_hput_R Lz KILL1 KILL2 z_killD_R)
    | |- RSDat _ _ (dsl_hdrop _ _ _) (dsl_hdrop _ _ _) _ => apply (dsl_hdrop_R Lz KILL1 KILL2 z_killD_R)
    | |- RSDat _ _ (dsl_hclear _ _) (dsl_hclear _ _) _ => apply (dsl_hclear_R KILL1 KILL2 z_killD_R)
    | |- _ => ratom_arena Lz Lz_req (@eq_refl _ Lz)
    end.

  (** op 27 [mutate]: driver-only, in lockstep by the rules alone *)
  Lemma op_mutateD_R : RSD (op_mutateD malloc1 get1 set1 zkd1 zki1) (op_mutateD malloc2 get2 set2 zkd2 zki2).
  Proof. unfold op_mutateD. rsolve_with ratom_z. Qed.

  (** J3 (e) (d): where a library step may run, on side 1's projection (VMR's PRE1 at this target) *)
  Definition PRE1z (d : dstate P1 zt zobj) : Prop := LROOM (length (d_blocks d)) ARM_ROOM /\ OKH (d_h d).
  Lemma PRE1z_keep : forall d d', d_blocks d' = d_blocks d -> d_h d' = d_h d -> PRE1z d -> PRE1z d'.
  Proof. intros d d' Hb Hh [H1 H2]. unfold PRE1z. rewrite Hb, Hh. exact (conj H1 H2). Qed.

  Lemma z_stepD_R k : (k < 28)%N -> forall E w, PRE1z (dmap fst w) ->
    RSDat E w (z_stepD malloc1 get1 set1 zstep1 zkd1 zki1 k) (z_stepD malloc2 get2 set2 zstep2 zkd2 zki2 k) eqA.
  Proof.
    intros Hk E w [HR HO]. unfold z_stepD. destruct (k =? 27)%N eqn:E27; [apply op_mutateD_R|].
    apply HA; [exact Hk| apply N.eqb_neq; exact E27| |].
    - rewrite d_blocks_dmap, length_map in HR. exact HR.
    - rewrite d_h_dmap in HO. exact HO.
  Qed.

  (** side 1's invariant laws at this target (VMR's Inv1Laws, the zlib target's components) *)
  Definition Inv1LawsZ (config payload : list Z) (IK IR : nat -> dstate P1 zt zobj -> S1 -> Model -> Prop)
      (IF : dstate P1 zt zobj -> S1 -> Model -> Prop) : Prop :=
    Inv1Laws Lz (dtD_name (zlib_targetD malloc1 get1 set1 zstep1 zkd1 zki1 zser_def zser_inf)) 28%N zt_init (z_beginD malloc1) (z_endD (St:=S1) (ptr:=P1)) (z_stepD malloc1 get1 set1 zstep1 zkd1 zki1)
             (z_killD zkd1 zki1) (z_serD get1 set1 zser_def zser_inf) PRE1z config payload IK IR IF.

  (** THE THEOREM OF THIS FILE: the zlib DSL's target_run in lockstep with itself over the two instances, from side 1's
      invariant at entry (J3 (e) (d)) *)
  Theorem runD_zlib_R E bitmap config payload IK IR IF (IL : Inv1LawsZ config payload IK IR IF) : CAP 0 [] [] E ->
    rsim (fun s1 mo1 s2 mo2 => RX E s1 mo1 s2 mo2 /\
            IK (Z.to_nat (rp_repeats config)) (init_dstate (zlib_targetD malloc1 get1 set1 zstep1 zkd1 zki1 zser_def zser_inf) bitmap config payload) s1 mo1)
         (runD_zlib malloc1 free1 get1 set1 zstep1 zkd1 zki1 zser_def zser_inf bitmap config payload)
         (runD_zlib malloc2 free2 get2 set2 zstep2 zkd2 zki2 zser_def zser_inf bitmap config payload)
         (fun r1 r2 s1 mo1 s2 mo2 => r1 = r2 /\ exists X, RX (X ++ E) s1 mo1 s2 mo2).
  Proof.
    unfold runD_zlib, zlib_targetD.
    intros HC0. eapply target_runD_RI with (IL := IL);
      first [exact HC0| reflexivity| exact Lz_req| exact ops28| exact z_beginD_R| exact z_endD_R| exact PRE1z_keep| exact z_stepD_R
            | exact z_killD_R| exact z_serD_R].
  Qed.
End Zlib.
End RSimD.

(* ===================================================================== *)
(** ** The chain tactics, GLOBAL edition (Ltac does not survive sections): for the per-arm lockstep lemmas of DslSpec/ZArmsFactsR
    and M2's files.  Judgement patterns carry RSDat's five parameters; an atom's hypothesis premises (node-semantics laws, lens
    laws, malloc/free pairs) become goals closed by [eassumption] from the client's section context. *)
(* ===================================================================== *)
Ltac grhead t := lazymatch t with ?f _ => grhead f | _ => t end.
Ltac grp_case := idtac; lazymatch goal with |- context [match ?x with _ => _ end] => destruct x end.
Ltac grp_side := cbv beta zeta delta [pureD modifyD modify mret ret retD]; autorewrite with rdmap; repeat (progress grp_case); reflexivity.
Ltac grb_side := unfold wfields; cbn [Datatypes.fst Datatypes.snd]; repeat (progress grp_case); cbn [Datatypes.fst Datatypes.snd]; autorewrite with rdmap; reflexivity.
Ltac grpure mw := let h := grhead mw in unfold h; eapply (RSDat_pureG _ _ _ _ _ _ _ _ _ mw); [reflexivity| grp_side| grp_side| grb_side].
Ltac gropen := unfold RSDat; cbv beta zeta delta [pureD modifyD modify putD ret retD]; autorewrite with rdmap;
               repeat (progress grp_case); apply RSDat_mret; grb_side.
Ltac grext_side := cbv beta zeta delta [modify]; autorewrite with rdmap; reflexivity.
Ltac hyps := try eassumption; try reflexivity.
Ltac gratom_prim :=
  idtac;
  lazymatch goal with
  (*            (set-15): the refusal; the client's Section needs an [HXmodels] hypothesis *)
  | |- RSDat _ _ _ _ _ _ _ (@refuseD _ _ _ _ _) (@refuseD _ _ _ _ _) _ => eapply refuseD_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (@fr_avail _ _ _ _) _ _ => apply fr_avail_R
  | |- RSDat _ _ _ _ _ _ _ (@get_cfg _ _ _ _) _ _ => apply get_cfg_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_u8 _ _ _ _) _ _ => apply dsl_u8_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_u16 _ _ _ _) _ _ => apply dsl_u16_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_u32 _ _ _ _) _ _ => apply dsl_u32_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_u64 _ _ _ _) _ _ => apply dsl_u64_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_flag _ _ _ _) _ _ => apply dsl_flag_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_choice _ _ _ _ _) _ _ => apply dsl_choice_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_bounded _ _ _ _ _ _) _ _ => apply dsl_bounded_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_take _ _ _ _ _ _) _ _ => apply dsl_take_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_rand _ _ _ _) _ _ => apply dsl_rand_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_fill _ _ _ _ _) _ _ => apply dsl_fill_R
  | |- RSDat _ _ _ _ _ _ _ (@aef_alloc_deny _ _ _ _) _ _ => apply aef_alloc_deny_R
  | |- RSDat _ _ _ _ _ _ _ (@aef_alloc_count _ _ _ _) _ _ => apply aef_alloc_count_R
  | |- RSDat _ _ _ _ _ _ _ (@tget _ _ _ _) _ _ => apply tget_R
  | |- RSDat _ _ _ _ _ _ _ (@tput _ _ _ _ _) _ _ => apply tput_R
  | |- RSDat _ _ _ _ _ _ _ (@get_handles _ _ _ _) _ _ => apply get_handles_R
  | |- RSDat _ _ _ _ _ _ _ (@handle_at _ _ _ _ _) _ _ => apply handle_at_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_hset _ _ _ _ _ _ _ _) _ _ => apply dsl_hset_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_hget _ _ _ _ _ _) _ _ => apply dsl_hget_R
  | |- RSDat _ _ _ _ _ _ _ (@get_live _ _ _ _) _ _ => apply get_live_R
  | |- RSDat _ _ _ _ _ _ _ (@dsl_fold _ _ _ _ _) _ _ => apply dsl_fold_R
  | |- RSDat _ _ _ _ _ _ _ (dsl_zalloc _ _ _) (dsl_zalloc _ _ _) _ => eapply dsl_zalloc_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_dup _ _ _ _) (dsl_dup _ _ _ _) _ => eapply dsl_dup_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_buf _ _ _) (dsl_buf _ _ _) _ => eapply dsl_buf_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_cstr _ _ _) (dsl_cstr _ _ _) _ => eapply dsl_cstr_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_vnote_v _ _ _ _ _) (dsl_vnote_v _ _ _ _ _) _ => eapply dsl_vnote_v_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_note _ _ _ _) (dsl_note _ _ _ _) _ => eapply dsl_note_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_vnote _ _ _ _) (dsl_vnote _ _ _ _) _ => eapply dsl_vnote_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (dsl_report _ _ _ _ _ _) (dsl_report _ _ _ _ _ _) _ => eapply dsl_report_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (emit_raw _ _ _) (emit_raw _ _ _) _ => eapply emit_raw_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (emitD _ _ _) (emitD _ _ _) _ => eapply emitD_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (znote _ _ _) (znote _ _ _) _ => unfold znote; eapply dsl_note_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (zreport _ _ _ _ _) (zreport _ _ _ _ _) _ => unfold zreport; eapply dsl_report_R; hyps
  | |- RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_ret
  | |- RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_ret
  | |- RSDat _ _ _ _ _ _ _ unrD unrD _ => apply RSDat_unr
  | |- RSDat _ _ _ _ _ _ _ (modify _) (modify _) _ => gropen
  | |- RSDat _ _ _ _ _ _ _ (modifyD _) (modifyD _) _ => gropen
  | |- RSDat _ _ _ _ _ _ _ (pureD _) (pureD _) _ => gropen
  | |- RSDat _ _ _ _ _ _ _ (putD _) (putD _) _ => eapply RSDat_put_ext; [grext_side| grext_side| grb_side]
  end.
Ltac grchain_with atom :=
  cbv beta; autorewrite with rdmap;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; grchain_with atom
  | |- RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; grchain_with atom
  | |- RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ => eapply RSDat_bind_eq; [grchain_with atom| intros ? ?; grchain_with atom]
  | |- RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ => eapply RSDat_bind_eq; [grchain_with atom| intros ? ?; grchain_with atom]
  | |- RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => destruct b; grchain_with atom
  | |- RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => destruct x; grchain_with atom
  | |- _ => atom
  end.
(** [grsolve_with atom] on a goal [RSD .. m1 m2] *)
Ltac grsolve_with atom := intros ?E0 ?w0; grchain_with atom.

(* ===================================================================== *)
(** ** J3 (e) (c): THE ROOM an arm's library grants consume. [LROOM l c] (CapLaws): a library of [l] blocks has room for
    [c] more grants. An arm that makes library grants is proved from room [kin] at its start: every atom of its chain is
    either a zliftD whose grants are at most [K] per call (room [k] to room [k - K], ZArmsFactsR.zliftD_Rk) or a GENERIC
    atom, which keeps the room by the FRAME: run it at [CAPr k := CAP /\ LROOM (length B) k], [LROOMr k l c := LROOM l
    (c + k)], a pair that satisfies every CapLaws field ([CL_r]), so every RSimD lemma and every closed helper applies *)
(* ===================================================================== *)
Section Room.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Variable CL : CapLaws RXcap CAP LROOM.
Context {T H : Type}.
#[local] Abbreviation W := (dstate (P1 * P2) T H).
#[local] Abbreviation MD1 := (MD S1 P1 T H).
#[local] Abbreviation MD2 := (MD S2 P2 T H).
#[local] Abbreviation RSDat := (RSDat (CAP:=CAP) step1 step2 Phi1 Phi2 RX).
Implicit Types (w : W) (E : list (P1 * P2 * Z)).

Definition CAPr (k : Z) : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop :=
  fun live A B E => CAP live A B E /\ LROOM (length B) k.
Definition LROOMr (k : Z) : nat -> Z -> Prop := fun l c => LROOM l (c + k).

Lemma CL_r k : 0 <= k -> CapLaws RXcap (CAPr k) (LROOMr k).
Proof.
  intros Hk. unfold CAPr, LROOMr. split.
  - intros live A B E n [HC _] H1 H2. exact (CL.(cl_DH_arena) _ _ _ _ _ HC H1 H2).
  - intros live A B E pq n [HC HR] H1 H2. split; [exact (CL.(cl_CAP_push) _ _ _ _ pq _ HC H1 H2)| exact HR].
  - intros live A B E [HC HR]. split; [exact (CL.(cl_CAP_release) _ _ _ _ HC)| exact HR].
  - intros live A B E req [HC _] HR Hr. apply (CL.(cl_DH_lib) _ _ _ _ _ HC); [| exact Hr].
    eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros live A B E b pq req [HC _] HR Hr. split.
    + apply (CL.(cl_CAP_lpush) _ _ _ _ b pq req HC); [| exact Hr]. eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
    + cbn [length]. apply CL.(cl_LROOM_push); [lia|]. eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros live A B B' E Hi Hl [HC HR]. split; [exact (CL.(cl_CAP_sub) _ _ _ _ _ Hi Hl HC)| exact (CL.(cl_LROOM_rem) _ _ _ Hl HR)].
  - intros l c c' Hc HR. eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros l c Hc HR. apply CL.(cl_LROOM_push); [lia|]. eapply CL.(cl_LROOM_mono); [| exact HR]. lia.
  - intros l l' c Hl HR. exact (CL.(cl_LROOM_rem) _ _ _ Hl HR).
Qed.

(** THE FRAME: a step in lockstep at [CAPr k] keeps room [k] *)
Lemma RSDat_frame_eq {A} k E w (m1 : MD1 A) (m2 : MD2 A) :
  RSimD.RSDat (CAP:=CAPr k) step1 step2 Phi1 Phi2 RX E w m1 m2 eqA -> LROOM (length (d_blocks w)) k ->
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k).
Proof.
  intros Hm HR. unfold RSimD.RSDat in *. eapply rsim_pre.
  - eapply rsim_post; [exact Hm|]. intros [a1 d1] [a2 d2] s1 mo1 s2 mo2 (w' & HQ & H1 & H2 & HX & HC & HR').
    exists w'. cbn [Datatypes.fst Datatypes.snd] in *. splits; [exact HQ| exact HR'| exact H1| exact H2| split; [exact HX| exact HC]].
  - intros s1 mo1 s2 mo2 [HX HC]. split; [exact HX| split; [exact HC| exact HR]].
Qed.

(** the chain's rules: an atom then its continuation (the room passes through); a compound left part whose continuation
    is carried in the post (no join point, so the room index never needs to be guessed); a last atom; the room's
    monotonicity *)
Lemma RSDat_bind_room {A B1 B2} k E w (m1 : MD1 A) (m2 : MD2 A) (f1 : A -> MD1 B1) (f2 : A -> MD2 B2) QB :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> RSDat E w' (f1 a) (f2 a) QB) ->
  RSDat E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 [<- HR]. exact (Hk w' a1 HR). Qed.
Lemma RSDat_bind_cps {A B1 B2} E w (m1 : MD1 A) (m2 : MD2 A) (f1 : A -> MD1 B1) (f2 : A -> MD2 B2) QB :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ RSDat E w' (f1 a1) (f2 a2) QB) ->
  RSDat E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 [_ Hk]. exact Hk. Qed.
Lemma RSDat_post_room {A} k E w (m1 : MD1 A) (m2 : MD2 A) (QB : W -> A -> A -> Prop) :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> QB w' a a) -> RSDat E w m1 m2 QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_post; [exact Hm|]. intros w' a1 a2 [<- HR]. exact (Hk w' a1 HR). Qed.
(** an arm's interface field from its room proof *)
Lemma RSDat_room_eqA {A} k E w (m1 : MD1 A) (m2 : MD2 A) :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k) -> RSDat E w m1 m2 eqA.
Proof. intros Hm. eapply RSimD.RSDat_post; [exact Hm|]. intros w' a1 a2 [Ha _]. exact Ha. Qed.

(* J3 (e) (d): rsim_conj1 / RSDat_conj1 live in Section RSimD (Generic), with the side-1-invariant judgement RSDatI *)

(** the VALUE-FACT route (                       ): an atom's post may also carry a fact [R] about its result, which the
    chain puts in context for the rest of the arm (R is absent, i.e. True, at every framed atom) *)
Lemma RSDat_bind_roomR {A B1 B2} k (R : A -> Prop) E w (m1 : MD1 A) (m2 : MD2 A) (f1 : A -> MD1 B1) (f2 : A -> MD2 B2) QB :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ R a1) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> R a -> RSDat E w' (f1 a) (f2 a) QB) ->
  RSDat E w (bindD m1 f1) (bindD m2 f2) QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_bind; [exact Hm|]. intros w' a1 a2 (<- & HR & HRa). exact (Hk w' a1 HR HRa). Qed.
Lemma RSDat_post_roomR {A} k (R : A -> Prop) E w (m1 : MD1 A) (m2 : MD2 A) (QB : W -> A -> A -> Prop) :
  RSDat E w m1 m2 (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ R a1) ->
  (forall w' a, LROOM (length (d_blocks w')) k -> R a -> QB w' a a) -> RSDat E w m1 m2 QB.
Proof. intros Hm Hk. eapply RSimD.RSDat_post; [exact Hm|]. intros w' a1 a2 (<- & HR & HRa). exact (Hk w' a1 HR HRa). Qed.

Lemma Forall_nthN {A} (P : A -> Prop) (l : list A) n d : Forall P l -> P d -> P (nthN n l d).
Proof. intros HF Hd. revert n. induction HF as [|x l Hx Hl IH]; intros n; cbn; [exact Hd|]. destruct (n =? 0)%N; [exact Hx| apply IH]. Qed.

(** dsl_hget's hit IS an entry of the handle table (the cursor step leaves the table alone): a fact of every entry, and of
    the empty one, holds of it *)
Lemma dsl_hget_Rk L kind k E w (P : handle H -> Prop) :
  Forall P (d_h w) -> P h_empty -> LROOM (length (d_blocks w)) k ->
  RSDat E w (dsl_hget (St:=S1) (ptr:=P1) L kind) (dsl_hget (St:=S2) (ptr:=P2) L kind)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) k /\ match a1 with Some (_, e) => P e | None => True end).
Proof.
  intros HF HP HR. unfold dsl_hget, dsl_choice.
  eapply RSimD.RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ d_h w' = d_h w /\ d_blocks w' = d_blocks w).
  - eapply RSimD.RSDat_bind with (QA := fun w' a1 a2 => a1 = a2 /\ d_h w' = d_h w /\ d_blocks w' = d_blocks w).
    + unfold dsl_u8, RSimD.RSDat, pureD. autorewrite with rdmap.
      destruct (d_fe w <=? d_pc w); apply rsim_ret; intros s1 mo1 s2 mo2 HRW.
      * exists w. cbn [Datatypes.fst Datatypes.snd]. splits; reflexivity || exact HRW.
      * exists (sd_pc w (d_pc w + 1)). cbn [Datatypes.fst Datatypes.snd]. splits; try reflexivity.
        exact (RSimD.RW_fields RX E w _ _ _ _ _ eq_refl HRW).
    + intros w1 b1 b2 (<- & H1 & B1). apply RSimD.RSDat_retg. cbv beta. splits; [reflexivity| exact H1| exact B1].
  - intros w2 st1 st2 (<- & H2 & B2). unfold RSimD.RSDat, pureD. autorewrite with rdmap.
    destruct (hscan L (N.to_nat (DSL_HANDLES L)) 0 st1 kind (d_h w2)) as [slot|]; apply rsim_ret; intros s1 mo1 s2 mo2 HRW;
      exists w2; cbn [Datatypes.fst Datatypes.snd]; splits; try reflexivity; try exact HRW.
    + rewrite B2. exact HR.
    + rewrite H2. apply Forall_nthN; [exact HF| exact HP].
    + rewrite B2. exact HR.
Qed.
End Room.

(** THE ROOM CHAIN. On a goal [RSDat E w m1 m2 QB] with a room hypothesis [LROOM (length (d_blocks w)) k] in context:
    [atomp] proves a budgeted atom's goal [RSDat E w a1 a2 (fun w' x1 x2 => x1 = x2 /\ LROOM .. ?k')] (or fails);
    every other atom is FRAMED: [fsetup k] poses the client's laws at [CAPr k] (at least [CL_r CL k _]) and [fatom] proves
    it at [CAPr k] exactly as [grchain_with] would. The leaves close the room by [cl_LROOM_mono] and lia. *)
Ltac gproom :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks ?w)) ?k' =>
      lazymatch goal with
      | HR : L (length (d_blocks w)) ?k |- _ => eapply (cl_LROOM_mono CLh); [| exact HR]; lia
      end
  end.
(** the room of the goal's witness (for a budgeted atom's spec) *)
Ltac gproom_k :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- RSDat _ _ _ _ _ _ ?w _ _ _ =>
      lazymatch goal with HR : L (length (d_blocks w)) ?k |- _ => constr:(k) end
  end.
Ltac gpframe fsetup fatom :=
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- RSDat _ _ _ _ _ _ ?w _ _ _ =>
      lazymatch goal with
      | HR : L (length (d_blocks w)) ?k |- _ =>
          eapply (RSDat_frame_eq _ _ _ _ _ k); [fsetup k; grchain_with fatom| exact HR]
      end
  end.
(** a scrutinee that is not a variable keeps its equation (a value fact about it may need it at a leaf) *)
Ltac gpdestr x := first [is_var x; destruct x | destruct x eqn:?Heq].
(** [gpchainR atompR leafR atomp fsetup fatom]: [gpchain] with the VALUE-FACT route. [atompR] proves an atom's goal
    [RSDat E w a1 a2 (fun w' x1 x2 => x1 = x2 /\ LROOM .. ?k' /\ ?R x1)] (or fails); the chain then has [R a] in context;
    [leafR] closes the value fact a leaf owes when the goal's own post carries one *)
Ltac gpchainR atompR leafR atomp fsetup fatom :=
  cbv beta; autorewrite with rdmap;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainR atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainR atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainR atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainR atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafR atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpleafR atompR leafR atomp fsetup fatom)
      else (eapply RSDat_post_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpleafR atompR leafR atomp fsetup fatom])
  end
with gpleafR atompR leafR atomp fsetup fatom :=
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) => split; [reflexivity| split; [gproom| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainR atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainR atompR leafR atomp fsetup fatom
  end
with gpatom atomp fsetup fatom := first [atomp | gpframe fsetup fatom].
(** no budgeted atom carries a value fact: the plain room chain *)
Ltac gpnoR := idtac; fail.
Ltac gpchain atomp fsetup fatom := gpchainR gpnoR gpnoR atomp fsetup fatom.
