(* SPDX-License-Identifier: MIT *)
(* reloc-zl14g5 affab58f49c3e878d03d2a54383f3f23 *)
                                                  
(** * GzP.GzClearP — gzclearerr on gzio_fuzzer's image (c1)
(* reloc_lits: moved to the unpatched link (inv3) *)

    gzclearerr (0x1789c): for a reading or writing handle, eof and past cleared when reading, then
    gz_error(state, Z_OK, NULL) inlined: the old message freed (unless the error is Z_MEM_ERROR) and
    dropped, the error cleared.  free by [GzCallees.free_spec].  The handle is rebuilt by
    [GzKeep.gz_rel_move].  [gzclearerr_ok] proves [GzContracts.gzclearerr_stmt]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzFrame GzContracts GzCallees GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzLeaf GzCall GzLibP GzKeep GzOpenKit.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_GzClearP () := KReplay.lz_vm "##ntI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only2Gz6GzDefs4gzst00I47Corelib4Init9Datatypes6option!sH>4prod!sF?li!t017Numbers7BinNums1Z00C!uSq;GzContracts5gz_ok!tm25Logic2eq00!vvy3gzx!uMt!t&+_x!t$y6g_mode!t'y4g_fd!u-|path!t'|size!t'|want!zCy5gzbuf!zE{4g_in!t%y5g_out!t&y8g_direct!u1|how!t&y7g_start!t+|level!t+y:g_strategy!u5|reset!~c}kip!t'}eek!~cy6gzstrm!~d{6!xF$m!xB|aga!#3ls!#>]-6in_in!~k}eof!w?|past!#@g73and00C56Stdlib6ZArith6BinInt1Z2leK!#Bm>1!u$zx_have!te>t!sB<3pow!u&@2!sD=8positive!sKI3!sKG!vA}nex!u}>mul!sC=opp!|8~7POS_MAX!|9zx_pos!#Jd<bool!{9>3eqb!}z}rr!t&zs_a!#Azz6s_n!#A{{6s_aoutC!#4'7no!#@0zGZ_READ!t+y4zle!wR{b_data!t'r5GzRel8out_live!|J,5Lists7ListDef6Forall00C!|k;3sn!#NWy7set!|M}4Z_OK!u/~msg!{H88eq_ind_r!#VT8or00K!#=,;1!#4r;>pow_pos_nonneg!t'84True!#5^=:pow!sf&K!#XA:1!#6d;:comparison!t2>7!sL%eK!#7S;list01I4!sg&9micromega:ZM!s1';!s|%!wx$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#:A<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!sj<!#bm&2!wk<8B!sl&C!z<@CZ!sT$Checker_soundK!#?c@1!sxA=!sx0C!zp<4find!w5I5!w5E7!#G;=N02!|e@3!sD@!yLF!tnF6K!#3rF2!#3QA!u>7!#3Q:2!vzD5Psatz06!sOK!tl=3nat!sEC1!t5K4!vl>3Pol01!#Lo?3!vBN!};G7!zbI1!#:E75False00".
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section GzClear.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable stack_of : gz_fn -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.

Hypothesis Hlaws : env_laws psegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law psegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law psegs addr zri iblocks.
Hypothesis Hfree : free_spec psegs gops gzio_callee_pc cstack_of addr env frame.
Hypothesis Hcstk : forall cf, 0 <= cstack_of cf.
Hypothesis Hstk_free : 16 + cstack_of CFree <= stack_of FGzclearerr.

Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).

(** A store of the zero register reaches the stepper as literal bytes; restate them as a cell's. *)
Ltac zfix :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?k)) _) =>
      replace (Z_to_le_bytes 8 k) with (le8 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?k)) _) =>
      replace (Z_to_le_bytes 4 k) with (le4 (wz k)) by (vm_compute; reflexivity); mem_after_store
  | _ => idtac
  end.

Ltac zs0 := zstep; zfix.

Ltac ileave := lazymatch goal with |- evt _ _ _ => apply evt_done | _ => idtac end;
  lazymatch goal with
  | |- ITree.impl _ _ (?c ?s) (ITree.epost (fun p => ?Q (fst p) (snd p))) ?ms => change (implM psegs c s Q ms)
  | _ => idtac
  end.

Lemma implM_gbind : forall {A B : Type} (c : M St A) (k : A -> M St B) s Q ms,
  implM psegs c s (fun a s' ms' => implM psegs (k a) s' Q ms') ms -> implM psegs (gbind gops c k) s Q ms.
Proof.
  intros A B c k s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'.
Qed.

Lemma implM_gret : forall {A : Type} (a : A) s Q ms, evt psegs (Q a s) ms -> implM psegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** A zeroed 8-byte cell as two zeroed 4-byte cells. *)
Lemma ce_split8z : forall m A cs k, nth_error cs k = Some (C8 (wz 0)) -> rw_cells psegs m A cs ->
  rw_cells psegs m A (list_repl cs k [C4 (wz 0); C4 (wz 0)]).
Proof.
  intros m A cs k Hk H. apply (rw_cells_repl m A cs k (C8 (wz 0))); [exact Hk| cbn; tauto| | exact H].
  apply bytes_eq_unsigned. vm_compute. reflexivity.
Qed.

(** The fields after eof and past are cleared (their cells now 0). *)
Lemma fields_eofpast : forall (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (set_past 0 (set_eof 0 g)) inp outp nxt start skip ni no how 0 0 rst ao.
Proof.
  intros g inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold gz_fields, out_live, comp_live in *. cbn [set_past set_eof g_size g_in g_out g_mode g_direct g_x g_start g_how
    g_eof g_past g_reset g_seek g_skip g_strm].
  split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
  split; [intros E; destruct (F4 E) as (? & ? & _ & _); repeat split; assumption|].
  (* 1.4: the writing conjunct pins past too; it is 0 in both the cell and the state *)
  split; [intros E; destruct (F5 E) as [Er _]; split; [exact Er| reflexivity]|].
  split; [exact F6|]. split; [exact F7| exact F8].
Qed.

(** Stores below the stack pointer leave what the gz layer owns alone. *)
Lemma ce_stk_keeps : forall c s m m1 O sp tp lo, env c s m O sp tp lo -> munch [(lo, bv_unsigned sp)] m m1 ->
  wmono psegs m m1 -> keeps psegs (fp_of addr O) m m1.
Proof.
  intros c s m m1 O sp tp lo He MU WM. pose proof Hlaws as (_ & _ & Lssep & _).
  pose proof (Lssep _ _ _ _ _ _ _ He) as Hs. apply (disj_all_keeps psegs _ _ m m1 MU WM).
  unfold disj_all. refine (Forall_impl _ _ Hs). intros [a b] Hab. cbn [fst snd disjoint_from] in Hab |- *.
  split; [lia| exact I].
Qed.

(** The saved registers (above the callee's stack pointer) across a call. *)
Lemma ce_fr_carry : forall c st st' m1 m2 (sp' : word) a cs, frame c st st' m1 m2 sp' [] ->
  rw_cells psegs m1 a cs -> bv_unsigned sp' <= a -> rw_cells psegs m2 a cs.
Proof.
  intros c st st' m1 m2 sp' a cs Hf H Ha. pose proof Hlaws as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Labove & _).
  apply (rw_cells_agree psegs m1 m2 a cs H). intros x Hx. eapply Labove; [exact Hf| lia| exact I].
Qed.

Lemma ce_keeps_cover : forall K K' m m', keeps psegs K m m' ->
  Forall (fun iv => exists jv, In jv K /\ fst jv <= fst iv /\ snd iv <= snd jv) K' -> keeps psegs K' m m'.
Proof. intros K K' m m' H HF. eapply keeps_sub; [exact H|]. apply not_outside_sub. exact HF. Qed.

Lemma ce_tail_cover : forall (g' : G) K,
  In (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE) K -> incl (fp_of addr (gz_owned dblocks iblocks g')) K ->
  Forall (fun iv => exists jv, In jv K /\ fst jv <= fst iv /\ snd iv <= snd jv) (tail_K addr dblocks iblocks g').
Proof.
  intros g' K H1 H2. constructor.
  - exists (addr (g_self g'), addr (g_self g') + GZ_STATE_SIZE). split; [exact H1|].
    cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
  - apply Forall_forall. intros iv Hiv. exists iv. split; [apply H2; exact Hiv| lia].
Qed.

(** gzclearerr's result relation. *)
Definition ce_R (g : G) (A : Z) : option G -> St -> mem -> word -> Prop :=
  fun r s' m' _ => gzf s' m' A r /\ gz_step (Some g) r 0 /\ api_ok r.

(** The API invariant after the error is cleared (and eof / past, when reading). *)
Lemma ce_api : forall (g g1 : G) mo, api_ok (Some g) ->
  g_x g1 = g_x g -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_size g1 = g_size g -> g_want g1 = g_want g ->
  g_out g1 = g_out g -> g_direct g1 = g_direct g -> g_how g1 = g_how g -> g_strm g1 = g_strm g ->
  g_junk g1 = g_junk g ->
  g_again g1 = g_again g ->
  (g_eof g1 = 0 \/ g_eof g1 = g_eof g) ->
  api_ok (Some (set_err Z_OK (set_msg mo g1))).
Proof.
  intros g g1 mo Ha Ex Emd Efd Esz Ew Eout Edr Ehow Estrm Ejk Eag Heof g' E. injection E as <-.
  destruct (Ha g eq_refl) as (Hsrc & Hwr & Her).
  unfold src_ok, wr_api, er_api, fresh_ok, msg_ok, out_ok, comp_live, in_off in *.
  cbn [set_err set_msg g_x g_mode g_fd g_size g_want g_out g_direct g_how g_strm g_eof g_err g_msg g_junk g_again].
  rewrite ?Ejk, ?Eag.
  rewrite ?Ex, ?Emd, ?Efd, ?Esz, ?Ew, ?Eout, ?Edr, ?Ehow, ?Estrm.
  split; [exact Hsrc|]. split.
  - intros Hm. destruct (Hwr Hm) as (F1 & F2 & F3 & _ & F5).
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|].
    split; [unfold Z_OK, Z_MEM_ERROR; intros E; lia| exact F5].
  - intros Hm. destruct (Her Hm) as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & _ & R13).
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
    split; [destruct Heof as [-> | ->]; [left; reflexivity| exact R4]|].
    split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [left; reflexivity|].
    split; [exact R10|]. split; [exact R11|]. split; [unfold Z_OK, Z_MEM_ERROR; intros E; lia|].
    destruct R13 as (R13 & R14 & _ & R16). split; [exact R13|]. split; [exact R14|].
    split; [unfold Z_OK, Z_BUF_ERROR; intros E; lia| exact R16].
Qed.

(** The result handle is sound. *)
Lemma ce_ok : forall (g g1 : G) (mo : option (ptr * list Z)),
  gz_ok g -> g_x g1 = g_x g -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_path g1 = g_path g ->
  g_size g1 = g_size g -> g_want g1 = g_want g -> g_in g1 = g_in g -> g_out g1 = g_out g ->
  g_direct g1 = g_direct g -> g_how g1 = g_how g -> g_start g1 = g_start g ->
  g_level g1 = g_level g -> g_strategy g1 = g_strategy g -> g_reset g1 = g_reset g -> g_skip g1 = g_skip g ->
  g_seek g1 = g_seek g -> g_strm g1 = g_strm g -> g_again g1 = g_again g -> in_int (g_eof g1) -> in_int (g_past g1) ->
  gz_ok (set_err Z_OK (set_msg mo g1)).
Proof.
  ltac2:(KReplay.run1z (kr_t_GzClearP ()) [] "#1@cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000p,3ptrp,2DSp,2ISO3S10Q10g001Mg001o!sH%g002OS11g002oS12O1O2S13O1g003MS14!so3f2O4g004nS15g005HS16g006dS17!sR7Q!s=63O4O3Q15Q12g008>S18!sJ7Q!s=64!sa09[S19!sJ7Q!s=65!sa+3g00;6S1:!sJ7Q!s=66!tD0<SS1;!sJ7Q!s=67!sa0>0S1<!sJ7Q!s=68!sa&g00?MS1=!sG%!wa$@kS1>!sW7Q!s=69!tQ+!si/BFS1?!sR7Q!s=6:!u<0CbS1@!sJ7Q!s=6;!sa0EAS1A!sJ7Q!s=6<!sa0F]S1B!sJ7Q!s=6=!sa0H;S1C!sJ7Q!s=6>!sa0IYS1D!sJ7Q!s=6?!sa0K:S1E!sJ7Q!s=6@!sa0LXS1F!sJ7Q!s=6A!sa0N5S1G!sJ7Q!s=6B!yy,OR!s>,O2S1Hg00Q1S1I!s[7Q!s=6C!tU0RNS1J!sJ7Q!s=6DO4O3g00SlS1Kg00UNS1L!sL81Q!sG$VjS1M!sG4EO4O1fDQ!#4d5GO4f0!s?7HO4g00XGS1NQ1Ng00XbS1Og00Y>S1Pg00Y\S1Q!#4t6IO4S1RO1S1SO2g00[9S1TQ1Sg00[US1Ug00\2S1Vg00\PS1Wg00]5S1XO1O1S1YQ!s@$]ZS1ZQ!s%,!sD$!sH%[O1S1\O2S1]O2O2Q!to$Q1OQ!te$^?S1^Q!tN%_O2!s>$_g00_\S1`Q1Y!#4:6!u$$aO2S1b!sx0g00`9S1cg00`VS1d!~~$b9S1e!t/&f!t/&fQ1d!s`+K!#7F6!t1$gO1!sH'9!sH7!sE&!uC&Q1aO2Q1TQ1aQ!ua4VQ1W!s%'!vX&hO1S1iO1S1j!#646!tP$k!u#&k!sh1!s%5ZQ!w-%l!w>'!s$/S1m!ud/@!uB>K!#4n6!ua6B!t~9n!ux&nQ1U!x'$VQ1lO1S1oO2S1p!tT/L!tTAM!sEAC!sEAD!sEAE!uYGF!uY9q!uY&qQ!uF-5Q12!#4F6I!}L$cUS1r!#3U$d5S1s!sc$PO2!t5$V!y#$n010!s#$20000O3!tx%g00dRS1t!t}Eg00enS1u!sJ,!#516!u7$vO3S1w!u<&w!wo-!y`%i!yH%xO1S1yO2S1z!}l6gJS1{!t:/!s{$|!zl&|Q!}O1!s^,hgS1}!s^4~!t[&~Q!t;%g00jDS20!vv'gg00j]S21O3O1!sr$}!u^AJ!#7i$!#3F:JO4S22O2O2pB1000!tx%!t>,aQ1P!t9%!#8S%l;S23!s1%mVS2!#6|%!#@26JO4!up%`Q!xa$Q1s!#3e6JO4Q21O2S25!xp'Q1Y!xs1Q!tq$3!tq%!#7z$o3S26!xD7!u0&!ts$Q!tn,?!tnE25!xm'!zD4!tO510QS27!uM$!xK%TQ1Pf!v^$Tf0!#4R0x!#4-'2O2i201cpB0120S28g0112S2!#6R%Q11Q12O1!#F/6IO4O3S2:!{w&T!uX':O2Q1yO2!~+$J!|,9O2!s$Q!#<D5g011OS2;!s>62mS2<g014HS2=!tO4HfIO5O5!#=C$!#3X'!#<m7KO4O1S2>!{j%2>!#924PQ1^!s`7LO4S2?O1S2@!}/%2@!{Z=!sS$AO2S2B!t,2cQ1dO1Q1eQ!ss%C!ss&C!#;kC!sz$D!#;k>L!#6U32A!u_&A!u_5!#;N7!t3$E!tb&EQ!#:iBL!#:i@L!#:iF!tA$F!tv&FQ!#:VBL!#:V@L!#:V@L!#:V@L!#:V@L!#:VF!uF$G!uF&G!#:VFLO4!#4n+2G!#:LHQ!#:G5!tn6!#:BA!t{$HO3S2I!u$&IQ!#9z4Q!#9u/!sV%J!y;&JQ!{J1!sY+}!sY4K!t1&K!t1'!#8S'2DQ!#9fLMO4S2LO3S2M!}8=!sK$NO2S2O!#9o92A!#9o/!#7u3>!sz7O!#9eE!tI$P!#9h%Q!#9h=N!#8?/Q!#9c5L!#9cM!tl42Q!#9c=!tJ37!sX$8Q!#8vFL!#8v$R!#8v2RO!#8v?L!#8vX!#7@C!w6$SO1S2T!zR&TQ2OO!#6v;!sQ$U!sQ&U!#6v02P!#6_>M!#6_4N!{:&N!#6_I!t{$V!tK&V!#6_CM!#6_@M!#6_F!tA$W!tv&W!#6_CM!#6_@M!#6_@M!#6_@M!#6_@M!#6_F!uF$X!uF&X!#6_FM!#6_/X!#6_\M!#6_@!#4D$Y!ti&Y!#6HD!sV$Z!x|&Z!zt2!yz+M!sw&M!#664P!#66MN!#Hv@NO4S2[O!#Hv:2N!#6,RN!#6,HN!#Hl'\!#6&=[!#6&CM!#6&M!ti42\!#6&=[!#6&]M!#6&$]!#6&2]O!#6&?M!#6&T!#Gx5Q!#Gs4Q2<Q!#Gi5LfM!#Gi5!#6m7OO4O1S2^!zt&^!yh=O!w+%O!#7-8!t%6P!t%%!#]0%2_!#G:CPO4S2`!#7Y>P!}h5;!sm9!#\>%2a!#7pI!s[$b!ty&b!#7pCP!#7p@P!#7pF!tA$c!tv&c!#7pCP!#7p@P!#7p@P!#7p@P!#7p@P!#7pF!uF$d!uF&d!#7pFP!#7p/d!#7p\P!#7p@!#6=5!t{$eO3S2f!u$&f!#8/D!sV$g!y;&g!|9&2a!{}1!sa+}!sa4h!t9&h!#8I4`!#8IMQO4S2iO3S2j!}e=!sK$kO2S2l!#8R:a!#8RRQ!#8RH!tI$m!#8U%n!#8U=k!#8UCP!#8UM!tl42n!#8U=k!#8U]P!#8U$o!#8U2oO!#8U?P!#8UV!#6jHQ!#6j$p!zZ&p!#G-1m!#6S>Q!|K42k!zg&k!#6<I!x`$q!tK&q!#6<CQ!#6<@Q!#6<F!tA$r!tv&r!#6<CQ!#6<@Q!#6<@Q!#6<@Q!#6<@Q!#6<F!uF$s!uF&s!#6<FQ!#6</s!#6<\Q!#6<@!#3q$t!ti&t!#5}D!sV$u!x|&uQ2lO!#5u52j!sw&j!#5c4m!#5cMR!#G-@RO4S2vO!#G-;k!#5ZRR!#5ZHR!#G-'w!#5W=v!#5WCQ!#5WM!ti42w!#5W=v!#5W]Q!#5W$x!#5W2xO!#5W?Q!#5WR!#G+_PfQ!#G+2!#6B?S!#6B$y!zw&y!#F-CTO4S2z!#6Y>T!|h5;!sm9{!{t&{!#6pI!s[$!#s;%2|!#6pCT!#6p@T!#6pF!tA$}!tv&}!#6pCT!#6p@T!#6p@T!#6p@T!#6p@T!#6pF!uF$!#v>%2~!#6pFT!#6p/~!#6p\T!#6p@!#5=5TO4S30O3S31!u$%31!#7/C!sV%!sI$OQ32!#F-&{!|j'!#770!#6g/!sa%3!t9&3!#7I4z!#7IMUO4S34O3S35!#7O<!sK$6O2S37!#7R:{!#7RRU!#7RH!tI$8!#7U$39!#7U<36!#7UCT!#7UM!tl439!#7U<!tJ4!#7UNTO!wD$!#xY23!#xYAT!#7UT!{W$38!#5j>U!{b436!y~&6!#5SI!ww$;!{>&;!#5SCU!#5S@U!#5SF!tA$<!tv&<!#5SCU!#5S@U!#5S@U!#5S@U!#5S@U!#5SF!uF$=!uF&=!#5SFU!#5S-3=!#5S\U!#5S@!#30$!#}j%3>!#5<D!sV$?!x|&?Q37O!#54535!sw&5!#4z3!~Y%!#4zIV!#EE@VO4S3@O!#EE:36!#4qRV!#4qHV!#EE&3A!#4n=@!#4nCU!#4nM!ti43A!#4n=@!#4n]U!#4n$B!#4n2BO!#4n?U!#4nP!#EC_TfU!#EC+!#D\7W!}l/!#5m4X!{|5;!sK7S3C!{0&C!#6+I!s[$D!|-&D!#6+CX!#6+@X!#6+F!tA$E!tv&E!#6+CX!#6+@X!#6+@X!#6+@X!#6+@X!#6+F!uF$!$-T%3F!#6+FX!#6+/F!#6+\X!#6+@!#4Q5!t{$GO3S3H!u$&H!#6CD!sV$I!y;&I!#57%3C!|$'!#DY>!sa$J!t9&J!#6]3!{q6X!#4\$!#6qIYO4S3KO3S3L!#6w<!sK$MO2S3N!#6z:C!#6zRY!#6zH!tI$O!#6}%P!#6}=M!#6}CX!#6}M!tl43P!#6}=M!#6}]X!#6}$Q!#6}2QO!#6}?X!#6}R!#5q:Y!{i43!#|3%3M!#5ZI!wj$R!{E&R!#5ZCY!#5Z@Y!#5ZF!tA$S!tv&S!#5ZCY!#5Z@Y!#5Z@Y!#5Z@Y!#5Z@Y!#5ZF!uF$T!uF&T!#5ZFY!#5Z/T!#5Z\Y!#5Z@!~{%U!ti&U!#5CD!sV$!$1,%3VQ3NO!#5;53L!sw&L!#D`4O!#4mMZ!#D`@ZO4S3WO!#D`;M!#4dRZ!#4dHZ!#D`'X!#4a=W!#4aCY!#4aM!ti43X!#4a=W!#4a]Y!#4a$Y!#4a2YO!#4a?Y!#4aN!#D^_XfY!#D^/!#5L4[!{[5!yT5\O4S3Z!zg&Z!#5cI!s[$[!{e&[!#5cC\!#5c@\!#5cF!tA$\!tv&\!#5cC\!#5c@\!#5c@\!#5c@\!#5c@\!#5cF!uF$]!uF&]!#5cF\!#5c/]!#5c\\!#5c@!#405!t{$^O3S3_!u$&_!#5zD!sV$`!y;&`!#D?&Z!{a'!#D?>!sa$!$0O%3a!#D?F\!#D?O]O4S3bO3S3c!#6V<!sK$dO2S3e!#6Y:Z!#6YR]!#6YH!tI$f!#6\%g!#6\=d!#6\C\!#6\M!tl43g!#6\=d!#6\]\!#6\$h!#6\2hO!#6\?\!#6\P!#<z-!$2u%3d!#59I!wI$i!z|&i!#59C]!#59@]!#59F!tA$!#zs%3j!#59C]!#59@]!#59@]!#59@]!#59@]!#59F!uF$!$+7%3k!#59F]!#59/k!#59\]!#59@!~Z%l!ti&l!#4zD!sV$m!x|&mQ3eO!#4r53!$<9%3c!#Cv4f!#4LM^!#Cv@^O4S3nO!#Cv;d!#4CR^!#4CH^!#Cv'o!#4@=n!#4@C]!#4@M!ti43o!#4@=n!#4@]]!#4@$p!#4@2pO!#4@?]!#4@L!#Ct_\f]!$Gw5!y35_O4S3!$u<%3q!#5BI`O4S3r!{D&r!#5BC`!#5B@`!#5BF!tA$!$3s%3s!#5BC`!#5B@`!#5B@`!#5B@`!#5B@`!#5BF!uF$!$4P%3t!#5BF`!#5B/t!#5B\`O!#CUR!t{$uO3S3v!u$&v!#5YD!sV$w!y;&w!#4M<!t'$x!{Y'!#Cl>!sx$y!tP&y!#ClF`!#ClOaO4S3zO3S3{!t}=!sK$|O2S3}!#6O:x!#6ORa!#6OH!tI$~!#6R$40!#6R=|!#6RC`!#6RM!tl440!#6R=|!#6R]`O4O3S41!#6R141O!#6R?`!#6RN!#50@aO4S4!sN$OQ42!#50Ca!#50@a!#50F!tA$!$-v%43!#50Ca!#50@a!#50@a!#50@a!#50@a!#50F!uF$4!uF&4!#50Fa!#50-44!#50\a!#50@!~:$4!#},%45!#4qD!sV$6!x|&6Q3}O!#4R53!$;O%3{!#CL4~!#4+Mb!#CL@bO4S47O!#CL;|!#3{Rb!#3{Hb!#CL&48!#3x<!tg$!#3x@a!#3xM!ti448!#3x<!tJ4!#3xNa!#3x$9!#3x29O!#3x?a!#3xJ!#CJ_`fa!#CJ2!#4c7cO4S4:!ze&:!#4cCd!#4c@d!#4cFdO4S4;!|X&;!#4cCd!#4c@d!#4c@d!#4c@d!#4c@d!#4cF!uF$!$6'%4<!#4cFd!#4c/<!#4c\dO!#BmR!t{$=O3S4!$3z%4!$3zD!sV%!$3z%4?!#3n<!t'$@!z|'!#Bm=!sx%!%1W%4A!#BmFd!#BmOeO4S4BO3S4C!t}=!sK$DO2S4E!#5p94@!#5pRe!#5pH!tI$F!#5s%G!#5s=D!#5sCd!#5sM!tl44G!#5s=D!#5s]d!#5s$H!#5s2HO!#5s?d!#5sL!#4Q:e!#4Q@e!#4QF!we$!%2t%4I!#4QCe!#4Q@e!#4Q@e!#4Q@e!#4Q@e!#4QF!uF$!$-s%4J!#4QFe!#4Q/J!#4Q\e!#4Q@!}[%!%5t%4K!#4:D!sV$L!#4:%LQ4EO!#3s54!$9+%4C!#3a3!}+%!#3MIf!#B6@fO4S4MO!#B6:4D!#3DRf!#3DHf!#B6'N!#3A=!$17De!#3AM!ti44N!#3A=!$17^e!#3A$O!#3A2O!#3A@e!#3AH!#B4_dfe!#{N/!#4+4g!#4+@h!#4+FhO4S4P!{$&P!#4+Ch!#4+@h!#4+@h!#4+@h!#4+@h!#4+F!uF$Q!uF&Q!#4+Fh!#4+/Q!#4+\hO!#AWR!t{$RO3S4!$4|%4S!#4CD!sV$!%<p%4T!#37<!t'$UO2O!#AWC!sx$V!tP&V!#AWFh!#AWOiO4S4WO3S4X!t}=!sK$YO2S4Z!#59:U!#59Ri!#59H!tI$[!#5<%!%5s=4Y!#5<Ch!#5<M!tl44!%5s=!tJ4!#5<Nh!#5<$!%5s24!%5sAh!#5<J!#40:i!#40F!wD$^!z<&^!#40Ci!#40@i!#40@i!#40@i!#40@i!#40F!uF$!$+}%4_!#40Fi!#40/_!#40\i!#40@!}:%`!ti&`!#3qD!sV$a!#3q%aQ4ZO!#A66!%DQ%4X!#A64[!#3+Mj!#A6@jO4S4bO!#A6;Y!~{Sj!~{Ij!#A6'c!~x>b!~xDi!~xN!ti44c!~x>b!~x^i!~x%d!~x3d!~xAi!~xG!#A4_hfi!#A4/!#3c4k!#3cFlO4S4e!z_&e!#3cCl!#3c@l!#3c@l!#3c@l!#3c@l!#3cF!uF$!%;^%4f!#3cFl!#3c/f!#3c\l!#@mS!t{$gO3S4!%<M%4h!#3zD!sV$!$3f%4i!~n=!t'$jO2O!#@mC!sx$!$0}%4k!#@mFl!#@mOmO4S4lO3S4m!t}=!sK$nO2S4o!#4p:j!#4pRm!#4pH!tI$p!#4s%q!#4s=!$-aDl!#4sM!tl44q!#4s=!$-a^l!#4s$r!#4s2r!#4s@l!#4sH!#3g@!v{$!$'v%4!$'vDm!#3g@m!#3g@m!#3g@m!#3g@m!#3gF!uF$!$'v%4!$'vGm!#3g/!$'v]m!#@LA!|q$u!ti&u!#3PD!sV$v!#3P%vQ4oO!#@L6m!sw&m!#@L4p!~cNn!#@L@nO4S4wO!#@L;n!~ZSn!~ZIn!#@L'x!~W>w!~WDm!~WN!ti44x!~W>w!~W^m!~W%y!~W3y!~WAm!~WE!#@J_lfm!$:25!#3B4oO4S4z!z>&z!#3BCp!#3B@p!#3B@p!#3B@p!#3B@p!#3BFpO4S4!$#L%4{!#3BFp!#3B/{!#3B\p!#@'S!t{$|O3S4!%<#%4}!#3YD!sV$~!#3Y%~!~M=pO4S50O!#98/!#@'8|O3S5!%9/%51!#@'Fp!#@'OqO4S52O3S5!#4L=!sK$4O2S55!#4O950!#4ORq!#4OH!tI$6!#4R$57!#4R<54!#4RCp!#4RM!tl457!#4R<!tJ4!#4RNpO4O3S58!#4R158!#4R@p!#4RF!#30:q!#30@q!#30@q!#30@q!#30@q!#30F!xd$9!{\&9!#30Fq!#30-59!#30\q!#30@!|:%:!ti&:!~qD!sV%!%;8%5;Q55O!~R65!$;>%5!%C64!{c%!~+Jr!#?L@rO4S5<O!#?L:54!}{Sr!}{Ir!#?L&5=!}x><!}xDq!}xN!ti45=!}x><!}x^q!}x%>!}x3>!}xAq!}xC!#?J_pfq!#Xn/!~c5s!~cAt!~cAt!~cAt!~cAt!~cGtO4S5?!|#&?!~cGt!~c0?!~c]t!#>mS!t{$@O3S5!$2h%5A!~zE!sV$B!~z&B!}n=!t'$!%20F!sx%D!tP&D!#>mFt!#>mOuO4S5EO3S5F!t}=!sK$GO2S5H!#3p:!%20Su!#3pH!tI$I!#3s%J!#3s=G!#3sCt!#3sM!tl45J!#3s=G!#3s]t!#3s$K!#3s2K!#3s@t!#3sD!~g;u!~gAu!~gAu!~gAu!~gG!xC$!%+B%5L!~gGu!~g0L!~g]u!#>LA!{q$!%5%%5M!~PE!sV$N!~P&NQ5HO!#>L6!%@>%5F!#>L4I!}cNv!#>L@vO4S5OO!#>L;G!}ZSv!}ZIv!#>L'!%<a=!tg$!}WAu!}WN!ti45!%<a=!tJ4!}WOu!}W%!%<a25!%<aAu!}WA!#>J_tfu!#>J/!~B5w!~BAx!~BAx!~BAx!~BGxO4S5R!{^&R!~BGx!~B0R!~B]x!#>'S!t{$SO3S5!%<D%5T!~YE!sV$!&F,%5U!}M=!t'$VO2O!#>'C!sx$!&D?%5W!#>'Fx!#>'OyO4S5XO3S5Y!t}=!sK$ZO2S5[!#3O:V!#3ORy!#3OH!tI$\!#3R%]!#3R=Z!#3RCx!#3RM!tl45]!#3R=Z!#3R]x!#3R$^!#3R2^!#3R@x!#3RB!~F;y!~FAy!~FAy!~FG!wz$!$-|%5!$-|Gy!~F0!$-|]y!#=bA!{P$!$-|%5!$-|D!sV%!$-|%5aQ5[O!#=b6!&Jd%5Y!#=b4\!}BNz!#=b@zO4S5!$-|<5!%6/Sz!}9Iz!#=b'!$-|=5!$-|Dy!}6N!ti45!$-|=5!$-|^y!}6%!$-|25!$-|Ay!}6?!#=`_xfy!#=`/!}y5{!}yA|!}yA|!}yG|O4S5!$/Z%5e!}yG|!}y0e!}y]|!#=AS!t{$fO3S5g!u$&g!~8E!sV$h!~8&h!}+=!t'$iO2O!#=AC!sx$!%9Y%5j!#=AF|!#=AO}O4S5kO3S5l!t}=!sK$mO2S5n!#3-:i!#3-R}!#3-H!tI$o!#31%p!#31=m!#31C|!#31M!tl45p!#31=m!#31]|!#31$q!#312q!#31@|!#31@!}};}!}}A}!}}G!wY$!&A}%5r!}}G}!}}0r!}}]}!#<xA!{/$!$/[%5s!}fE!sV$t!}f&tQ5nO!#<x6!%?]%5l!#<x4o!|yN~!#<x@~O4S5uO!#<x;m!|pS~!|pI~!#<x'v!|m>u!|mD}!|mN!ti45v!|m>u!|m^}!|m%w!|m3w!|mA}!|m=!#<v_|f}!#<v/!}X4p+01@!}[@p+01A!}^F!sN&S5x!z}&x!}aF!s[&!}d-x!}d\!tw:!#<f@!u++yO3S5!$-B%5z!~%E!sV${!~%&!%95<!t-+|O2O!#<lC!s{$!$'M%5}!#<lE!v^'!~tLp+01BO4S5~O3S60!u-@BO4S61O2S6!#3';!%-CR!s}&O!#3-D!tO+3!#34$64!#34<61!#34B!y~+!#37H!tu864!#3:<!tP4!#3:M!zv'3S65!#3=165!#3=?!{X+O!#3@9!~1>B!~1J!wJ$!&;D%66!~1JB!~1/66!~1`B!#<rA!{/$7!to&7!}oE!sV$8!}o%68Q6!}M860!sw&0!};4!zO%!||MC!#<u?!sH&S69O!|s;61!|sVC!|sLC!#<~&6:!|p>9!|pGB!|pQ!tr46:!|p>9!|paB!|p%;!|p3;!|pDB!|p;!#=0^!}q$!t+%!#=6-!}a8D!}aJEO4S6!%5&%6<!}aJE!}a0<!}a`E!#<lV!u+$=O3S6!%53%6!%53D!sV%!%53%6?!|l@!t-$!%56F!s{%!$%L%6A!#<lIE!#<lRFO4S6BO3S6C!u-@!sN$DO2S6!%5?:6@!~wVF!~wL!tO$!%5E%6!%5E=6D!~zGE!~zQ!tu46!%5K=6D!~zaE!~z%!%5N26H!~zDE!~z=!}eD!v~$!%4^%6I!}eJF!}e0I!}e`F!}eA!zc%!%4/%6J!}KE!sV$K!}K&KQ6!%2D76!%2D%6!%2D46F!|XQG!#<HCGO4S6LO!#<H;D!|OVG!|OLG!#<H'M!|L>L!|LGF!|LQ!tr46M!|L>L!|LaF!|L%N!|L3N!|LDF!|L9!#<FbE!t&%!$Vx4!}=8HO4S6O!zS&O!}=JI!}=/!s~9!sI$!}T^I!#<;VIO4S6PO3S6!%1q%6Q!}nE!sV$!&?`%6R!|_@!t-$SO!#<;E!s{$!$#\%6T!#<;II!#<;RJO4S6UO3S6V!u-@!sN$WO2S6X!~j;S!~jVJ!~jL!tO$Y!~m&Z!~m>W!~mGI!~mQ!tu46Z!~m>W!~ma!'_{$6[!~m3[!~mD!'_~9!}BCJ!}BEJ!}BbJ!#;pA!z@$!&92%6\!}$E!sV$]!}$&]Q6X!|^76!%9@%6!%9@4!y`%!|5MK!#;pCKO4S6^O!#;p;W!|+VK!|+LK!#;p'_!|%>^!|%GJ!|%Q!tr46_!|%>^!|%aJ!|%%`!|%3`!|%DJ!|%7!#;nbI!t$%!#;n'!|r>L!|rEL!|rbM!#;6VMO4S6aO3S6b!|;&b!}4E!sV$c!}4&c!{}@!t-$dO!#;6E!s{$!$#S%6e!#;6IM!#;6RNO4S6fO3S6g!u-@!sN$hO2S6i!~0;d!~0VN!~0L!tO$j!~3&k!~3>h!~3GM!~3Q!tu46k!~3>h!~3a!'S7$6l!~33l!~3D!'S:7!|2@N!#9~A!y0$!$}_%6m!{pE!sV$n!{p&nQ6i!{N76!$,g%6g!#9~4j!z}QO!#9~COO4S6oO!#9~;h!ztVO!ztLO!#9~'!$+%=!tm$!zqDN!zqQ!tr46!$+/=!tP4!zqRN!zq%!$+226q!zqDN!zq5!#9|bM!s~%!#d4-!{b8P!#8nVQO4S6rO3S6!$'+%6!$'+D!sV%!$'+%6t!zm@!t-$uO!#8nE!s{$!&5d%6v!#8nIQ!#8nRRO4S6wO3S6x!u-@!sN$yO2S6z!|x;u!|xVR!|xL!tO${!|{&|!|{>y!|{GQ!|{Q!tu46|!|{>y!|{a!'Dw$6}!|{3}!|{D!'Dz5!{f=!xd%!'>&%6~!{LEwO3S7!xd$OQ70Q6z!{&76!$'S%6x!#8J4{!zYQS!#8JCSO4S7!ug$!zP9y!zPVS!zPLS!#8J&72!zM=7!$#PGR!zMQ!tr472!zM=7!$#PaR!zM$73!zM273!zMDR!zM3!#8HbQ!s|%!#`64!#7~D!'>,$7!&9+%74!{UD!sm9UO4S75O3S7!&7[%76!z`@!sV$7O!#8=D!s{%8!tm&8!#8=IU!#8=RVO4S79O3S7:!u-@!sN$;O2S7<!|k:77!|kVV!|kL!tO$=!|n&>!|n>;!|nGU!|nQ!tu47>!|n>;!|na!'7o$7?!|n3?!|nD!'7r3!{4=!xb%!+=-%7@Q7<!zP77!%14%7:!z>4!wR%!z#MW!#7cCWO4S7AO!#7c:7;!yvVW!yvLW!#7c'B!ys>A!ysGV!ysQ!tr47B!ys>A!ysaV!ys%C!ys3C!ysDV!ys1!#7abU!sz%!#7a4!#6rD!'0y$7!'=D%7D!yl@X!v|%O!#6l@!t79!&|O$7!'=:%7E!#7'IY!#7'RZ!t6%F!u?@ZO4S7G!|,<!s[9YO4!|DVZ!|DL!tc$H!|G&I!|G>G!|GGY!|GQ!tu47I!|G>G!|Ga!xz&J!|G3J!|GD!'&N1!#6b3!%$Q%7!%$Q4!vx%!y^M[!#6bC[O4S7K!y[<7G!yDV[!yDL[!#6b'L!yA>K!yAGZ!yAQ!tr47L!yA>K!yAa!~,&M!yA3M!yADZ!yA/!#6`bY!sx%!#6`-!#5RM!&{E$7!+C3%7N!#5RI\!#5RR]!zrD]O4S7!%0K<7O!zrV^!zrL!&sY'7!%0Q=!u/9^O4S7Q!{4G]!{4Q!u447!%0q=!tP4!{4R!&s|$7!+L%27R!{4D!&t#/!wz1Q!wzV_!wzL_!wz+S!wzS_O4S7T!wzG^!wzQ!u447S!wz>T!wza^!wz%U!wz3U!wzD^!wz,!#4-b]!sv%!#4-&!#@8A`!#@8Wa!y&La!y&&!y#S!t0%!x|Da!x|Qb!u-L!&d;&!yC=!u-9b!u-4!yZR!&c-$7V!yZ3V!yZD!&c1,!vO=b!vOQc!vOLc!vOZc!vOcb!vO%W!vO3W!vODb!vO'!}%ca!st%!}%+!w@8d!w@Qe!w@Le!w@Ze!w@c!&Oa$7X!w@3X!w@D!&Od'!tEWf!tE%!'MV27Y!tEDf!tE%!x]ce!sr%!x]+!u6RhO4O!#fD2!saJi!sa$!u]C!&9R%!t/Wj!t/Hj!#wx$!vdai!sp%!#GN'!txRl!txHmO4S7ZO1g015fS7[Q16!+5u5p+01nO4S7\!sF$!#I$-Qf0!vj%T!s2&!+w-8!sL'O!s2&!#H$?!t9$]O2S7^!sq2!+7j'!sv-!s2$!+7VB!s}+_O1S7`!sN'9!sN<aO1S7b!u<0!ta%cQ1TQ7]!u]$S7dO2S7e!sM-!&tE6!s{+fO2S7gQ1OQ7fQ1mO2S7hO2S7i!t^'@!sa<jO1S7k!sN'A!sN<lO1S7m!wD1B!sT<nO2S7o!uH$nQ1pO2S7!s'$q!t7'L!sa:O1S7r!sK'M!sK>s!sK'C!tS<tO1S7u!sN'D!sN<vO1S7w!sN'E!sN<xO1S7y!uy1F!sT<zO2S7{!uy$!&&?$S7|O2S7}!sd$!#DH$G!sd<~!#9s+7z!$=|BS8!#RM$KQ2<O!$'xSnO4S81O3S82O2S83Q1TQ82Q1zO2S84O2S85!sy1!#c8-!s_%6O2S87Q1OQ86Q7^O2S88O2S89!s_'!#T77!sb%:O2S8;!tC$!#k<$S8<O2S8=!#MU,_Q2!sR$>O1S8?!#SpIoO4S8@O3S8A!~t@!sN$BO2S8CO2S8D!#=-$S8EO2S8FQ!#O-/]!#I&%S8G!#I,No!#?:$S8H!#?=E!t^$!%h7%8!%h7=8B!#?++S8K!w-&8Gg016DS8LQ8>!u,'!&B~$S8M!#4z$!#ACL!u/+N!u/,8!%hO=!tb1OQ!#?LU!zM$!t|$QO3S8R!uN$!#:B&8!%^&&S8S!#9s<!si$TO1S8U!u4%!%XB%!s$3S8W!s?9O2i211gpB0121Q7[!zC&1!#9t1Q!#:q9!x0$XO1S8!%Na%8Y!#:\%S8Z!si1^Q!sO%[O2S8\!|P$[!|P$O2S8]!sR-!+K++!sW%!+j{%8^!#:@%S8_!sQ$K!#:T$NQ!#9[$!#9:$!#8W$!#85$!#7k$!#70$!#6i$!#6J$!#6$$!#5^$!#5<$!#4Y$!#3b3!~m%!~:+!}_-f0!}^&`O1Q!|W'!#<'$!|>+!{i1f1!{N&a!{NI!tB'GQ8LQ8`Q!{80!zc0a!zcIQ!y2;!s$;i221z!y/$2!y/'a!y/&!xJ%!w|%!wT'Q8IO1S8!#>/$!wb,!w\~!w\4Q!#3S$3S8cO1S8d!w`-S8!tW$!wc:!#4N820!#\\&8f!w{<S8g!~j2hQ!x%0c!x%$S8i!x+9f!x+<S8j!t$2k!x2T!x,-3Q8PQ13Q!x,8!w}'!#CV9oO4O1S8lQ!x@~!x@&!wn&!vc$8!t,$!#6U;f0O3S8m!#LV18m!#I%&!#5j$!s$Qi231p!vT$3!{[']!{[01NQ!#4l'1`Q1Yf!yt$!%GT'!vn/!vO%!#5,%P!sO%o!,EG%]O2S8p!sZ%!vkv1NQ!#@5'8!%IA-8=Q8d!s?$!#>j%f!{G$q!#kJ8f!&?9$S8rO1S8s!|K08gf1!#4^4sQ!{P48jf!$9OaoO4O3S8tO3S8!#Fe$!x\+t!#;m'v!x_&S8wO2!s$O!#5:0f!x]<8CO!t,$xQ!xV@!}k$Q1TQ8B!#;R'!#Gr-j!xw%zQ1Of0!#L2$8{!xw&!xq|!u1&|Q!xt:!#D`820O4S8}O2S8~!y7,S9!x3%!#6t'B!#DZ&91!y82Q!sc$9!y<391!y<$S93!y?2!sV&4!#:S+wO2S95O2!s$M!x=-!#Ul%O1!#F+9nO4!sK0!#5q'!xQ:!x61!#Q^9oO4S9!$>2%96!'G$%S97Q!xOs!x<%!wS%9!#j{8!}/$2S98Q!wJ-!vmV1!vm3?!vmm!v8~!v8>!y$920!#dB%!vM,S99!sm$!zi'98Q!z^2!s$O!#H70j!#3r/!vEG!#B8,!vIv!#B2&91!#@I&rO!#M^P!v_,4O3S9:!vE_!#79'l!vEV!#[P9!}S$;O1S9<Q!vm1!vg~8c!yR'!$@8%!v?$!v:&S9=!v=&S9>!uv'S9?!s,%@O2S9AO2S9B!s@'CO!vODn!vOT!v,'!#^W9!#D/$9D!uM&!#@T'pO2S9EO2S9FQ!tgGt!tgZ!tH+!#_v>!xJ$!,V'%9!,V'&S9HQ!xG2!xc&!vp'!u+Ev!u+`!tO7!#`[9!w,&I!tt/A!tt=!tv3x!tvr!tW'!#b19!t|&J!t|/@!t|?!t~3z!t~x!t_'!#cg9!u+&K!sQ$F!sQ$!}R$!#bg,!#Ft$!$yd?!}V%!ucO~!uc~9!#^R&!#f&>!|,$!&CH%9!&CH&S9MQ!uy'f0!#Ro+9!&C6AS9N!u|UHQ81Q1!u@$!u|}!uG-!#hE9oO4Q9NO3S9O!sQ$!#gsAf0O3S9P!vW&P!$[UB!sU%Q!#D-%Q!#HI%!sU'!#gE6!sX%!&<f%9R!t/'!#Ho$!sO01O3Q!#HX-Q!#9$+!s$E!#?a/8T!zM~!zM%!wO%!w&IQ8@O3S9!'GH%9!'GHD!sV%!'GH%9T!w+:8!%S8%8A!vs=!#jr820O4!w331!#=o&9=Q1NQ!#Q@$8v!#5R%O2!s$S!|$%g016^S9U!u_-QQ7\O1S9VO2S9W!v0$V!#V0$9XO2S9Y!v61^!sU&ZO2S9[!v/$Z!#nZ$9\O2S9!#e38!sZ%!sL$_!sZ$!#e6$S9`O2S9a!sZ1]O1S9bQ7_O2S9!#wf$_!t`&!sZ$!#wf,9bQ7aO2S9f!sM$!,Oh$S9gO2S9hQ1!#\/0!sY,jO2S9i!sY$j!sY&!s9$k!sM1lO2S9l!sM$l!sM&mO2S9n!sz$q!sS0!#vy8mO4S9oO2S9p!vx$o!sm&qO2S9r!sg1M!sg<sO2S9t!sg$s!sg&uO2S9v!t}1tO2S9w!t}$t!sM&xO2S9y!sM1vO2S9z!sM$v!sM&{O2S9|!sM1!sa$}!sM$x!sM&~O2S:0!us$!#Es-!u8+PO2S:1Q1T!y@$]O2S:2O2S:!#a>$!#_^-F!s+$!}p$!#o5$!#nO$8S!st,8TO2S:4!|`$T!st&5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:KO2S:LO2S:MO2Q9UQ9WQ9Xg0179S:!'\-$oO2S:O!uh'YO2S:P!|8'o!~m%1!'XR$!#HN%:Q!s/'R!sN'!s\$Sg017aS:Tg018=S:!-,D$of1O3pB0000i242Ha!}|$4S:VQ:SQ:T!si'!t-+pB1!sF$WQ!to&yO2S:XQ!td,y!td,!${x'S:Y!s/'Z!t#&!tO&y!tO,!tI'[!tI1z!tI3\!tI'\O2S:]!tI-\O2Q:!tA+^!s/'_!tA1\!tA5`!tA1]!tA3af1g018aS:bg019;S:cg019a!v}'O2Q:PeS:dO1S:eQ:^f4Q!s3%fQ:Yf7!s3&gQ:Qp-0Q12g01:BS:hg01:bS:iO1Q11Q:iO1g01;NS:jQ12f1O2S:kg01;lS:lQ12!sE$<JS:mg01<nS:n!s;'=YS:og01>8S:pQ:pg01>XS:qg01?8S:rQ!sQ&Q:oQ!sG$Q!sB%\S:s!sB:@@S:t!tz%@kS:uQ12!}8&vg01ANS:wg01B5S:!#Hx$XO2S:yO4g01BXS:zO7S:{g01C8S:|!t27f3O6S:}O7g01C\S:~Q:pO1Q:{O8g01D>!sZ,qO2S;0g01D`f0f2Q:bQ1rg01ERS;1O!#U$$rg01F2f0f2O2Q;1O3dg01F^!u+%f1O3O4S;2i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!y?$8i294__p!s4%9S;3!x;%Q1NQ8of!$3F&P!w~$;4!yY-8!s+$9S;5!$6w$!#yx:28O4S;6O1S;7!#4@$;8Q;7p+01\O3i2:7__arith!tl$:i2;6__sat8!s6$;i2<!s6%6!s6$<i2=!s6%4!s6$=i2>!s6%3!s6$>!s<'?!s<%5!s6$?!sb'@!s<%7!s6$@!t0%Q:OQ:RQ:VQ:WQ:XQ:ZQ:[Q:\Q:]Q:_Q:`Q:aQ!{h$Q!{a$Q!{Z-Q:hQ!{P/Q:kQ!{<&Q:m!y77Q!zv9Q:}Q!zt9Q!zo$Q:yg01G=S;9g01GdS;:!s<$!{$%YO2S;;g01HGS;<Q1[O1O3S;=O4Q!zr$;>O7Q!zJ';>O8Q;0Q;2!yG%!y;%!y2%!y&%!xz'?!xz+f1Q!#oq$Tf1!#3R2!xw+@f0!#3t%;7O2S;A!xU,!xJ%!w6%!wR%!wn%!wz/!wp/!wf/O4Q9UQ9]Q:M!s/$[Q9\!wzYQ;3Q!zm%OQ1^Q!zS%B!#j}?!z{$CO2S;DO2S;EQ;Bp+01X!uIa!z1`!z45g01HeS;F!sA$jQ12f2O2f1g01ICS;G!yi$O4S;H!zZ[!#5A84O6S;I!zuCQ:wg01IaQ12Q;;Q!#6W%!-K1%2S;JO3!ze+K!ze/K!zeCi2A4__x!#Ht$A!zs'L!vE,1Nf2!#qz$8qO2O!s2$!$B4%f!#IV%!{+2A!{2'M!{2,BO2S;NQ;C!xj+4!xj_!{5&aQ:L!s/$_Q9`!x~rQ!xX]!x:>g01JDS;O!xE%O2Q:wQ;J!x&+PQ;I!x,/P!#3lG!w}&!wz/!w>$cf0O1f1O!{1$!s8&1O1f!w{>!wx&e!~6&Q!#MC$;RQ!s1$p!%2V$!x$_!wl~!wlQ!}'H!wb/S!w_/S!w_[!|[&!#t`$!|Z$!wUF!#R,%;QO2S;TQ1dQ;Q!wRf!|T&eQ:K!s/$cQ9d!#=_~!#=_M!w`?!|L%;=O2S;UQ:wQ:y!wk+VQ:}!wn/V!#==JW!#C9+1OQ9bf0O2!#C@&9bf1!#=D8X!#C=%8!#;=;!$>#$S;ZQ;Yp+01P!#;;~!#;;:Q;?Q!#?@&9bQ;YO2S;[!t`i!y[&hQ:J!s/$fQ9g!tt[WQ!vp+9!vp<\!vp&]Q;\p+01L!vp~!vpL\O2S;^!t`i!vp%7eQ:I!s/$cQ7d!#C2bTQ;!,I@$S;_Q;Cp+01H!vV~!vVH1PQ!#DD$`!t`i!vV&iQ:H!s/$gQ7h!#4}~!#4}i!#KE%j!#>K$!#4z,a!#4z1a!#4zH!#Q2,z!#Q2'j!#4p8!wO&<!|{<!-3k$S;cQ;bp+01D!#I&~!#I&A!#P5~!#P51!wP$!w^%mO2!wX+d!wU/d!wURf1Q!$:_$Of1!s}$!wU<jQ;bO2S;e!w;i!#7H%kQ:G!s/$iQ9j!#7He@!yK<f!#3p%gQ;fp+01@!#7H~!#7HJfO2S;h!t`i!vp&nQ:F!s/$lQ9m!vpfA!vp<i!vp&jQ;if{!vm~!vmLiO2S;k!t]f!#7\%qQ:E!s/$oQ7p!#;4d!$/a7!vj%l!$1F$;mQ;lfw!#4~~!#4~~!#4~Q;9Q!#^'$;;Q;<Q1lO1!#V1,n!#5--n!#GYJo!#51-9E!#]p'p!#GR8p!#>4+lO2S;q!wFf!}?&rQ:D!s/$pQ9q!}?f!#vP627O4S;r!}?$Q;rp+01b!}?~!}?Lr!t]k!vj&vQ:C!s/$tQ9u!vjfM!vj<!#yH$Q;sp+01a!vj~!vjLs!t]k!vj&yQ:B!s/$wQ9x!vjfC!#5';!#|e%;uQ;tfk!vj~!vjLtO2S;v!t]f!vj&|Q:A!s/$zQ9{!vjfD!vj<w!vj&xQ;wfg!vj~!vjLwO2S;y!t]f!vj%:0Q:@!vj$}Q9~!vjfE!vj<z!vj&{Q;zfc!vj~!vjLzO2S;|!t]f!#@G%}Q:?!s/${Q7|!#@GeF!vj<!-:l$S;~Q;}f_!vj~!vj>oQ!#=^-}O2S<0!t]f!vj%80Q:>fQ!za$3Q:=!s/$1Q:2!t|Z!#gR3!#q|$!#BD+!#bD?!#b9$v!#A[%!#AI:Q:1f0!uq_Q:bQ:cg01JgO2!u~&5Q:<!s/$3Q84!yjf!%'zC!yw$<1O3S<!%'o%<3Q<2fS!#GE~!#GE~!#GEax!#GE-<4!#GE,<4!#UMT!$U[$!vt$5!#GL'!s5$6!#UZ;PQ<2O2S<7!wMf!yl&9Q:;!s/$7Q88!ylcO!$E?0!yR%8Q;DO2S<9Q<8fO!#4P~!#4P<LQ!#yn,<8O2S<:Q;C!t`%!#p=e8FQ::!s/$=Q8E!s/$;Q8<!{Q\!s%e!|;t!#v/<!$$iO5O6S<;!s[R6O6S<<!s[R7O6S<=!s[R8O6S<>!s[R9O6S<?!s[R:O6S<@!s[R;O6S<A!s[R<O6S<B!s[R=O6S<C!s[R>O6S<D!s[R?O6S<E!s[R@O6S<F!s[RAO6S<G!s[RBO6S<H!s[RCO6S<!|%SDO6S<J!s[REO6S<K!s[RFO6S<L!s[<!s=Q{!t4;GO6S<MO7!sF;HO6S<N!sF=IO6S<OO7!s$KQ!$CZ-!#<}Fi2B4__p!$4U$Bi2C4__p3!s4$Ci2D4__p4!s4$Di2E4__p5!s4$Ei2F4__p6!s4$Fi2G4__p!t$%Gi2H4__p!t0%Hi2I4__p9!s4$Ii2J5__p1!$J$$Ji2K!s5$!$Ch$Ki2L!s5$!t]%Li2M!s5$!t^%Mi2N!s5$!t_%Ni2O!s5$!t`%Oi2P!s5$!ta%Pi2Q!s5$!tb%Qi2R!s5$!tc%Ri2S!s5$!td%Si2T5__p2!td%Ti2U!s5$!td%Ui2V!s5$!td%Vi2W!s5$!td%W!#:7U!s%5!#AI+Nf!s0$3Q1Nf4Q1Nf5Q1Nf6Q1Nf7Q1Nf8Q1Nf9Q1Nf:Q1Nf;Q1Nf<Q1Nf=Q1Nf>Q1Nf?Q1Nf@Q1NfAQ1NfBQ1NfCQ1Nf!$ol'NQ8ofEO2fFO2fGO2!s$KQ!$H36!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wf!%,%0;!+3b&S<P!$}UN9!%bqJ29O4S<Q!%=5$<R!%ljQ!sd%S!%4l3<PQ8L!u9'!&on$S<T!s7'f!$xK+!$|?M!uI4<R!%C7<!tb3!%6#Q28O4O3S<!%r}2<!%r}+!$\H'J!#N+;VO2S<WQ1TQ<!$c=%<X!zA,S<YQ20Q<TO!%~GI!w3%ZO3S<!%;y%!u]$S<\!$X{'<]Q1T!sq1!#I-$^Q1z!u+%<:Q<9O2S<_!s4$7Q<3O2S<`!uH-t!uH<!-&l%<!/4=&S<b!$mx>28O!&nQ,;}!%W<C<c!tc$0Q;~O2S<dQ1NQ;|Q;{O2S<e!s4$yQ;xO2S<f!s4$vQ;uO2S<g!u5-M!u5<!+qP%<h!u5+i!s^-L!s^<!'jJ%<j!s^+k!tL$qQ;mO2S<l!s4$kQ;jO2S<m!s4$hQ;gO2S<n!s4$eQ;cO2S<o!s4$`Q;_O2S<p!s4$^Q;!y2$q!s4$[Q;ZO2S<r!s4$TQ;RO2S<s!s4$NQ;EO2S<t!s4$AQ;8O2S<uQ<^p+025OI!#Lk^!#LN~!#LN~!#LNf!#L3<!#Kp<!#KU<!#K:<!#Jw<!#J\<!#JA<!#I~<!#Ic<!#IH<!#I,<!#Hj<!#HO<!#H4<!#Gq<!#GV<!#G;<!#Fxj<MQ<4O7Q<NO7Q!#F#W!#[~KB012B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$!#Cq~!#Cq|fEQ<5!#CqU!#_j6!s+$!#Cq~!#CqH<YQ<]!#]`&^O2Q<_Q<`Q<bQ<cQ<dQ<eQ<fQ<gQ<iQ<kQ<lQ<mQ<nQ<oQ<pQ<qQ<rQ<sQ<tQ!#8TjO4Q8?!#8Y~!#8Y>Q!$Rb%2!$XV$KMQ:ig01Kmg01LY!s;%MBS<v!s1&kS<wQ!s%'g01NJS<!/s{,g01Ni!sQ%OR!s-%P3!$^P%Q!sk$!s`$xO1O2O3O3g01PQO!#:%'O3!#mn+FQ12!s+'!#mz$f2!s<84!$aQ%4O2O4f4!s>'O4O4f!sn1!sN%3O2!sL/!sX1!#;HAg01Q=!#5;8!#j+?!$aR$ZQ1h!vD&Qa!$ag,Z!s+'X!/we,!#jG$O6S<y!#TH+!#=,O<<!sW;!sy-;KO8O7S<z!t3[!#=&~!#=&~!#=&~!#=&~!#=&Q<M!s@<N!s@<O!s@;!#\Y9JO6!sr<z!s[;KO6!#>&D!s$'S<{!z_C!sH-!{;$!s$$!$aGFi2X4__x!#Z2$Xi2Y4__x!#[o$Y!s+$!#?#~!#?#F!#7}T!s%2!#84-!%Ag%2f!#6}$RHS<|!#Td'f5!sE&3f4O3Q!s@,Of!#U]$Yf3O2!%9O/!#?VhfEQ1NfFQ1NfGQ1NfHQ1NfIQ1Nf!%G9$Nf6!th&4f5!th2!&Sp%f4!th/fKO2!s$KQ!u7~!u7%f!%Fd%f7!u<&5f6!u<24!u<&5O2O2S<}!u?+LO2!s$KQ!s]'!s+8!$i>0X!s+$Y!s+$!#B{~!#B{E!#_h1<!'V2&S<~!#_hN:!#_hK:!%ut&=0!#_eR:O4S=!%mS4<~!#_e+!#`j$!%_[&!$TB89O4S=2!#_|W!u]4=!->F==!%n}`29O4O3S=!&B02=3!#_|I!u^$!'#v%=4!#Zk%!zm+!sc%!%GG2<ZO3S=5O2Q1OQ=5Q<\!sS2u!sS4!+&$%=6!%HL-!#_A=!te$!+$l%=!%14$!wK+!#_>89O!'NiB!s{%8Q!'NlF!u>$=!'%?%=8!'dM-!u+%E!t/<!,-U%=9!u++!s[+D!s[<!&{9%=:!s[5C!s[<!-3^%=;!s[5M!s[<!'{o%=<!s[5L!s[<!/?5%==!s[11!%^m9!s[%!'zv%=>!v\5A!s[<!+~N%=?!tm4=2!sA&2!tS2!%p;9!sv%!'#S%=@!-8=-!#Pk$!%Ox%<S!v$59!sv<!%O\%=A!s[4<!'hI%<Q!tn2!/WA>!s~+BO1S=!0>c%=!0>c/!w,%^Q!sI%!&yv%=D!}+5Q!sI&!&y0%=E!ws4<[!tq&[!&jw'1Q<QQ<SQ<[f:fLp!&T}%26ON!#S9^!%CW$!$2Z%KQ:9f=!s1$OQ:8f9!s1$RQ:7f5!s1$SQ:6f1Q9UQ:4Q:5!$H&a<XQ<Vf:!$G]~!$G]C<W!tRfO4!s$UQ1NQ!%Tr$!%TI$!%Ss$!&M%$!&:&F1KQ9oO1!s1'sO1Q!&=5<eQ7Zp+01YO6!&D+9mO4p+01ZO6!%^n9!sG&[O6!%b89!sG&\O6!%eJ9!sG&]O6!%gq9!sG&^O6!%j89!sG&_O6!%lk9!sG&`O6!%o%9!sG&aO6!%ry9!sG&bO6!%z}9!sG&cO6!&#59!sG&dO6!%~Y9!sG&eO6!&H09!sG&fO6!&/09!sG&gO6!&6i9!sG&hO6!&G[9!sG&iO!&Ve:!sG&jO!&Vf2!sV6!&YEOl!t+%5O5S=FO4S=GO1S=!/A\%=H!#5`-!#6Q-!sL$!/AR%=I!%B-;Q!sz%JO2S=K!so2!#8++!st%!-7U%=L!&W[B!s{&M!||+!w;5!sI$O!%ca0=!+,p%=J!uK5!#;P6!t5&!,,j%=N!-LeB!sV&O!te,A!teG!|H5!so&!%iS%=!-2:C!s|/!&Vu6!sF2C!sFBD!sFBE!uLHF!uL:!#>&%=!-2@F!sY$!#Er+=!-2A\!tq8!$Q^@!t~&RO3S=!#A#%=!%iyD!sV%!%iy%=TQ!{\1!sY+}!sY4!/=A%=U!''@3=M!$-r$=VO!$'cF!~\Pmp+01n!~\%!'C9@Q=WO4S=XO!#Xr0!tu-J!#R:&=Y!#R:J!s{$!v?%!#R8?!sN$!#R6%!+%B=!tl$!#Qt0=YQ8LQ=V!ts'O!#QOS!tr6=!+%D=!tR3!#QMN!zd%3S=!+%B2=!+%B@!{D&O2!s$Se!&kS6!{^%\eQ=\ei2Z6HagainpB012Zi2[5Hple!s5%[f1f0O2n20!uz'12!s/&i2\1!#ai$\i2]5Hpath!s5$]!sZ=!sU'^7Hout!t3'^!sW+1!sW;_6Hin!sV'_!sVE`5Haout!s5$`!sU'1!sU<a5Hn!sU'a!t+Eb4H!vN'b!sTEc4Herr!s4$c!sTEd5Hseek!s5$d!sUEe5Hski!&Li$e!sUEf6Hrese!u`%f!sVEg6Hstra!sV%g!sVEh6Hlevel!s6$h!sVEi6Hpast!s6%i!sVEj5Heof!s5%j!sUEk6Hstar!u5%k!sVEl4Hhow!s4$l!sTEm7Hdirec!t,%m!sWEn5Hwan!sU%n!sUEo5Hsize!s5$o!sUEp3Hfd!s3$p!sSEq5Hmod!t&%q!sUEr4Hpos!s4$r!sTEs5Hnex!u^%s!sUEt5Hhav!tZ%t!sU?2!sU$u3Hg'!s3$ui2v5!yW$!sb$vi2w4Heof!s4$wi2x3Ea!&dR$xi2y5Estrm!s5$yi2z4Esk!$K`$zi2{3Es!}&%{i2|3Er!ub%|i2}4Est!}t%}i2~3Elv!s3$~i303E!tH%30i314E!yQ&31i323Ed!s[$32i334E!#3c%33i343E!#3B$34i352E!sZ%5i363Esz!s3$6i372E!~3$37i383E!xG%38i393Em!s3%9i3:2Ex!s2$:i3;2H!ub$3;i3<2mo!s2$<i3=2g1!s2$=!u-$1o").
Qed.

(** From 0x178c0 (eof / past settled, the handle now [g1]): gz_error(state, Z_OK, NULL) inlined. *)
Lemma ce_tail : forall (g g1 : G) (m m1 : mem) (c : Cl) (s : St) (lo : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32)
    (nxt inp outp start skip ni no ti to how eof1 past1 rst ao : Z) (pad0 pad1 p1 p2 : list byte),
  env c s m (owned (Some g)) sp tp lo ->
  rw_cells psegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_mem psegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate psegs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  api_ok (Some g) -> (g_mode g = GZ_READ \/ g_mode g = GZ_WRITE) -> gz_ok g -> 0 < addr (g_self g) -> addr (g_self g) + GZ_STATE_SIZE < 2 ^ 63 ->
  lo <= bv_unsigned sp - stack_of FGzclearerr -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  g_self g1 = g_self g -> g_x g1 = g_x g -> g_mode g1 = g_mode g -> g_fd g1 = g_fd g -> g_path g1 = g_path g ->
  g_size g1 = g_size g -> g_want g1 = g_want g -> g_in g1 = g_in g -> g_out g1 = g_out g ->
  g_direct g1 = g_direct g -> g_how g1 = g_how g -> g_start g1 = g_start g ->
  g_level g1 = g_level g -> g_strategy g1 = g_strategy g -> g_reset g1 = g_reset g -> g_skip g1 = g_skip g ->
  g_seek g1 = g_seek g -> g_err g1 = g_err g -> g_msg g1 = g_msg g -> g_strm g1 = g_strm g ->
  g_junk g1 = g_junk g -> g_again g1 = g_again g ->
  in_int (g_eof g1) -> in_int (g_past g1) -> (g_eof g1 = 0 \/ g_eof g1 = g_eof g) ->
  env c s m1 (owned (Some g)) sp tp lo -> frame c s s m m1 sp [] ->
  munch [(addr (g_self g), addr (g_self g) + 136)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 ->
  rw_cells psegs m1 (addr (g_self g)) (head_cells addr g1 nxt inp outp start skip how eof1 past1 rst pad0 pad1) ->
  gz_fields addr g1 inp outp nxt start skip ni no how eof1 past1 rst ao ->
  implM psegs (gbind gops (gz_error gops g1 Z_OK None) (fun g2 => gret gops (Some g2))) s
    (gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] [] (fun r => owned r)
       (ce_R g (addr (g_self g))))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz 0x17a9c) fc None m1 (seg_rom psegs)).
Proof.
  intros g g1 m m1 c s lo ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc nxt inp outp start skip ni no ti to how eof1 past1 rst ao pad0 pad1 p1 p2
         Henv Hzs Hmem Hz Hdisj Hrng Hapi0 Hrw Hgok HA0 HA1 Hlo Hsp Hfc
         Es Ex Emd Efd Ep Esz Ew Ein Eout Edr Ehow Est Elv Estr Ers Esk Esk2 Eerr Emsg Estrm Ejk Eag Heof Hpast Heof0
         Henv1 Hfr1 MU WM Hmi1 Hhead Hf1.
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst. assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  pose proof (Hcstk CFree) as HcF.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (Hapi0 g eq_refl) as (Hsrc & Hwr & Her).
  assert (Hmok : msg_ok g)
    by (destruct Hrw as [E|E]; [destruct (Her E) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & _); exact Hm
                               | destruct (Hwr E) as (_ & _ & _ & Hm & _); exact Hm]).
  pose proof (keep_intro _ Hzs) as KHzs. clear Hzs.
  (* stores inside the head keep what the result keeps *)
  assert (Hkh : forall (g' : G) mA mB, g_self g' = g_self g ->
            incl (fp_of addr (gz_owned dblocks iblocks g')) (fp_of addr (gz_owned dblocks iblocks g)) ->
            munch [(addr (g_self g), addr (g_self g) + 136)] mA mB -> wmono psegs mA mB ->
            keeps psegs (tail_K addr dblocks iblocks g') mA mB).
  { intros g' mA mB Es' Hinc MUh WMh. apply (disj_all_keeps psegs _ _ mA mB MUh WMh). unfold disj_all, tail_K.
    constructor.
    - cbn. rewrite Es'. unfold GZ_OFF_STRM, GZ_STATE_SIZE. split; [lia| exact I].
    - apply Forall_forall. intros iv Hiv. apply Hinc in Hiv.
      pose proof Hdisj as Hd. unfold gz_fp, gz_allocs, fp_of in Hd. cbn [map ivs_disjoint fst snd] in Hd.
      destruct Hd as [Hd _]. rewrite Forall_forall in Hd. specialize (Hd iv Hiv). cbn.
      unfold GZ_STATE_SIZE in Hd. split; [lia| exact I]. }
  assert (EO : forall mo, owned (Some (set_err Z_OK (set_msg mo g1))) =
                          (g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                          ++ (fst (g_path g), zlen (snd (g_path g)) + 1)
                          :: (match mo with Some (p, bs) => [(p, zlen bs + 1)] | None => [] end)
                          ++ z_allocs dblocks iblocks g).
  { intros mo. unfold owned, gz_allocs, gz_owned, z_allocs. cbn [set_err set_msg g_self g_size g_in g_out g_path g_msg g_strm].
    rewrite Es, Esz, Ein, Eout, Ep, Estrm. reflexivity. }
  unfold head_cells, gz_head, msg_addr in Hhead. rewrite Emsg in Hhead.
  unfold implM. apply impl_from_evt.
  destruct (g_msg g) as [[p bs]|] eqn:Em.
  - (* a message: freed (msg_ok: the error is not Z_MEM_ERROR), then dropped *)
    assert (Hp : 0 < addr p /\ addr p + (zlen bs + 1) < 2 ^ 63).
    { rewrite Forall_forall in Hrng. apply (Hrng (addr p, addr p + (zlen bs + 1))).
      exact (in_allocs_fp addr dblocks iblocks g (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs Em)). }
    pose proof (Lssep _ _ _ _ _ _ _ Henv1) as Hss. unfold GzContracts.owned, gz_allocs, fp_of in Hss.
    cbn [map] in Hss. apply Forall_cons_iff in Hss. destruct Hss as [HsA _]. cbn [fst snd] in HsA.
    unfold GZ_STATE_SIZE in HsA.
    assert (Hzb : 0 <= zlen bs) by (unfold zlen; lia).
    zstep. zstep. br K.
    zstep. rewrite sx32_wz by (rewrite Eerr; lia). zstep. zstep. brf K2.
    { exfalso. assert (Ee : g_err g1 = Z_MEM_ERROR)
        by (apply (mod64_inj (g_err g1) Z_MEM_ERROR); [rewrite Eerr; lia| unfold Z_MEM_ERROR; lia| exact K2]).
      rewrite Eerr in Ee. pose proof (Hmok Ee) as E. rewrite Em in E. discriminate E. }
    assert (Hne : g_err g1 <> Z_MEM_ERROR)
      by (intros E; apply K2; rewrite E; reflexivity).
    (* the old message, freed: free(msg) in a 16-byte frame *)
    assert (Hinc2 : incl (fp_of addr (gz_owned dblocks iblocks (set_err Z_OK (set_msg None g1))))
                         (fp_of addr (gz_owned dblocks iblocks g))).
    { unfold gz_owned, z_allocs; cbn [set_err set_msg g_size g_in g_out g_path g_msg g_strm].
      rewrite Esz, Ein, Eout, Ep, Estrm, Em; intros iv Hiv; unfold fp_of in Hiv |- *; rewrite ?map_app in Hiv |- *.
      cbn [map app] in Hiv |- *; apply in_app_or in Hiv; apply in_or_app.
      destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right].
      destruct Hiv as [Hiv|Hiv]; [left; exact Hiv| right; right; exact Hiv]. }
    pose proof (Hkh (set_err Z_OK (set_msg None g1)) m m1 ltac:(cbn; exact Es) Hinc2 MU WM) as Kt1.
    pose proof (keep_intro _ MU) as KMU. pose proof (keep_intro _ WM) as KWM. clear MU WM.
    pose proof (Lstk _ _ _ _ _ _ _ Henv1) as Hst1.
    assert (Hs16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply ge_sp_minus; lia).
    assert (Hsp16 : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0).
    { rewrite Hs16. replace (bv_unsigned sp + -16) with (bv_unsigned sp + (-1) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hsp. }
    pose proof (munch_refl [(lo, bv_unsigned sp)] m1) as MU2. pose proof (wmono_refl psegs m1) as WM2.
    carve_frame 16%nat Hst1.
    zstep. zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with Hm : mem_inv psegs ?m1', MU : munch _ m1 ?m1', WM : wmono psegs m1 ?m1' |- _ =>
      pose proof (Lpush c s m1 m1' (owned (Some g)) sp (wz (bv_unsigned sp + -16)) tp lo Henv1 ltac:(rewrite Hs16; lia)
                    ltac:(eapply munch_weaken; [|exact MU]; intros x [Hx _]; cbn [outside]; split; [exact Hx| exact I])
                    WM Hm) as Henv1';
      pose proof (Lloc c s m1 m1' sp [] lo MU WM ltac:(do 3 eexists; split; [eassumption| lia])) as Hfrl;
      pose proof (ce_stk_keeps c s m1 m1' (owned (Some g)) sp tp lo Henv1 MU WM) as Kt2;
      clear MU WM; rename m1' into m1''
    end.
    assert (EOg : owned (Some g) =
                  ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                   ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ (p, zlen bs + 1) :: z_allocs dblocks iblocks g).
    { unfold GzContracts.owned, gz_allocs, gz_owned. rewrite Em. cbn [app]. f_equal. rewrite <- app_assoc. reflexivity. }
    rewrite EOg in Henv1'.
    apply evt_done. ileave.
    apply implM_gbind. unfold gz_error. rewrite Emsg. cbv iota.
    apply implM_gbind. apply implM_gbind.
    replace (negb (g_err g1 =? Z_MEM_ERROR)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hne).
    cbv iota.
    eapply implM_mono.
    { eapply (Hfree ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                     ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) (z_allocs dblocks iblocks g) p (zlen bs + 1));
        [exact Henv1'| reflexivity| rewrite Hs16; lia| exact Hsp16| exact Hfc]. }
    intros [] st2 ms2 Hpost.
    destruct Hpost as (x0 & x1 & x2 & y0 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & x3 & x4 & x5 & x6 & F2 & fc2 & m2 & Ems &
                       Hfc2 & Henv2 & Hfr2 & Hkp2 & _).
    subst ms2.
    replace (ret_pc (wz 96968)) with (wz 96968) by (apply bv_eq; vm_compute; reflexivity).
    zh_drop_all_tac.
    apply implM_gret. apply evt_done. cbv beta.
    apply implM_gret. apply evt_done. cbv beta. apply implM_gret.
    (* back in gzclearerr's frame; the frame popped *)
    pose proof (ce_fr_carry _ _ _ _ _ _ _ _ Hfr2 FR ltac:(rewrite Hs16; lia)) as FR2.
    pose proof (stk_of_rw_cells psegs _ _ _ FR2) as Hsfr. cbn in Hsfr. change (Z.of_nat 16) with 16 in Hsfr.
    replace (bv_unsigned sp + -16 + 16) with (bv_unsigned sp) in Hsfr by lia.
    pose proof (Lpop c st2 m2 _ sp _ tp lo s m _ Henv2 Henv ltac:(rewrite Hs16; lia) ltac:(rewrite Hs16; exact Hsfr))
      as Henv3.
    assert (Hfr12 : frame c s st2 m m2 sp []).
    { refine (Ltrans _ _ _ _ _ _ _ _ _ (Ltrans _ _ _ _ _ _ _ _ _ Hfr1 Hfrl) _).
      exact (Lmono _ _ _ _ _ sp _ [] [] Hfr2 ltac:(rewrite Hs16; lia) (fun x H => H)). }
    assert (HinA2 : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                       (fp_of addr (((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g)
                         ++ buf_allocs (g_out g)) ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ z_allocs dblocks iblocks g)))
      by (left; reflexivity).
    lazymatch type of Hhead with rw_cells _ _ ?A0 ?cs0 =>
      pose proof (rw_cells_keeps _ _ _ A0 cs0 _ _ Hkp2 HinA2 ltac:(lia) ltac:(cbn [cells_size csize Nat.add]; unfold GZ_STATE_SIZE; lia) Hhead) as Hhead2 end.
    clear Hhead.
    pose proof (Lmi _ _ _ _ _ _ _ Henv3) as Hmi3.
    pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m2) as MU3.
    pose proof (wmono_refl psegs m2) as WM3.
    pose proof (keep_intro _ Henv2) as KHenv2. clear Henv2.
    assert (EO2 : ((g_self g, GZ_STATE_SIZE) :: (if g_size g =? 0 then [] else buf_allocs (g_in g) ++ buf_allocs (g_out g))
                   ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ++ z_allocs dblocks iblocks g
                  = owned (Some (set_err Z_OK (set_msg None g1)))).
    { rewrite EO. cbn [app]. f_equal. rewrite <- app_assoc. reflexivity. }
    rewrite EO2 in Henv3, Hkp2.
    zstep. zstep. zstep. zstep.
    zs0. zs0. zstep.
    lazymatch goal with Hm : mem_inv psegs ?m3, MU : munch _ m2 ?m3, WM : wmono psegs m2 ?m3 |- _ =>
      destruct (Lown c st2 m2 m3 _ sp tp lo Henv3
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                        unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd set_err set_msg g_self] in Hx;
                        destruct Hx as [Hx _]; cbn [outside]; rewrite Es in Hx;
                        split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                  WM Hm) as [Henv4 Hfr4];
      pose proof (Hkh (set_err Z_OK (set_msg None g1)) m2 m3 ltac:(cbn; exact Es) Hinc2 MU WM) as Kt4;
      rename m3 into m3'
    end.
    assert (Kt2' : keeps psegs (tail_K addr dblocks iblocks (set_err Z_OK (set_msg None g1))) m1 m1'').
    { apply (ce_keeps_cover _ _ _ _ Kt2). apply ce_tail_cover.
      - left. cbn. rewrite Es. reflexivity.
      - intros iv Hiv. unfold GzContracts.owned, gz_allocs, fp_of. cbn [map]. right. apply Hinc2. exact Hiv. }
    assert (Kt3' : keeps psegs (tail_K addr dblocks iblocks (set_err Z_OK (set_msg None g1))) m1'' m2).
    { apply (ce_keeps_cover _ _ _ _ Hkp2). apply ce_tail_cover.
      - left. reflexivity.
      - intros iv Hiv. unfold GzContracts.owned, gz_allocs, fp_of. cbn [map]. right. exact Hiv. }
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc2|].
    split; [exact Henv4|].
    split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr12 Hfr4)|]. split; [apply keeps_nil|].
    unfold ce_R. split; [|split].
    + split.
      * split; [cbn; rewrite Es; reflexivity|].
        eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m3' g
                  (set_err Z_OK (set_msg None g1)) nxt inp outp start skip ni no ti to how eof1 past1
                  rst ao pad0 pad1 p1 p2 KHzs Hmem Hz Hdisj Hrng Hsrc);
          [cbn; exact Es| cbn; exact Ein| cbn; exact Eout| cbn; exact Ep| cbn; exact Estrm| cbn; exact Esz
          | cbn; exact Emd| cbn; exact Edr
          | unfold gz_live; cbn [set_err set_msg g_mode g_reset]; rewrite Emd, Ers; reflexivity| left; reflexivity
          | eapply keeps_trans; [exact Kt1| eapply keeps_trans; [exact Kt2'| eapply keeps_trans; [exact Kt3'| exact Kt4]]]
          | | exact Hf1].
        unfold head_cells, gz_head, msg_addr. cbn [set_err set_msg g_x g_mode g_fd g_path g_size g_want g_direct
          g_level g_strategy g_seek g_err g_msg].
        exact Hhead2.
      * intros g' E. injection E as <-.
        split; [exact (ce_ok g g1 None Hgok Ex Emd Efd Ep Esz Ew Ein Eout Edr Ehow Est Elv Estr Ers Esk Esk2 Estrm
                          Eag Heof Hpast)|].
        split; [exact HA0| exact HA1].
    + split; [intros E; discriminate E|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
      cbn. rewrite Emd. split; [reflexivity|]. unfold gz_used. cbn. rewrite Ex, Esk, Esk2. lia.
    + exact (ce_api g g1 None Hapi0 Ex Emd Efd Esz Ew Eout Edr Ehow Estrm Ejk Eag Heof0).
  - (* no message: the error cleared *)
    zstep. zstep. if_lit. zs0. zstep.
    apply evt_done. ileave.
    apply implM_gbind. unfold gz_error. rewrite Emsg. cbv iota.
    apply implM_gbind. apply implM_gret. apply evt_done. cbv beta zeta.
    cbv iota.
    apply implM_gret. apply evt_done. apply implM_gret. apply evt_done.
    replace (set_err Z_OK g1) with (set_err Z_OK (set_msg None g1))
      by (destruct g1; cbn in Emsg |- *; rewrite Emsg; reflexivity).
    lazymatch goal with Hm : mem_inv psegs ?m2, MU : munch _ m ?m2, WM : wmono psegs m ?m2 |- _ =>
      destruct (Lown c s m m2 (owned (Some g)) sp tp lo Henv
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                        unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                        destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                  WM Hm) as [Henv2 Hfr2];
      pose proof (Hkh (set_err Z_OK (set_msg None g1)) m m2 ltac:(cbn; exact Es) ltac:(unfold gz_owned, z_allocs; cbn [set_err set_msg g_size g_in g_out g_path g_msg g_strm]; rewrite Esz, Ein, Eout, Ep, Estrm, Em; apply incl_refl) MU WM) as Hk2;
      rename m2 into m2'
    end.
    unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split.
    { rewrite EO. unfold GzContracts.owned, gz_allocs, gz_owned in Henv2. rewrite Em in Henv2. exact Henv2. }
    split; [exact Hfr2|]. split; [apply keeps_nil|].
    unfold ce_R. split; [|split].
    + split.
      * split; [cbn; rewrite Es; reflexivity|].
        eapply (gz_rel_move addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri m m2' g (set_err Z_OK (set_msg None g1)) nxt inp outp start skip ni no ti to how eof1 past1
                  rst ao pad0 pad1 p1 p2 KHzs Hmem Hz Hdisj Hrng Hsrc);
          [cbn; exact Es| cbn; exact Ein| cbn; exact Eout| cbn; exact Ep| cbn; exact Estrm| cbn; exact Esz
          | cbn; exact Emd| cbn; exact Edr
          | unfold gz_live; cbn [set_err set_msg g_mode g_reset]; rewrite Emd, Ers; reflexivity| left; reflexivity
          | exact Hk2| | exact Hf1].
        unfold head_cells, gz_head, msg_addr. cbn [set_err set_msg g_x g_mode g_fd g_path g_size g_want g_direct
          g_level g_strategy g_seek g_err g_msg].
        exact Hhead.
      * intros g' E. injection E as <-.
        split; [exact (ce_ok g g1 None Hgok Ex Emd Efd Ep Esz Ew Ein Eout Edr Ehow Est Elv Estr Ers Esk Esk2 Estrm
                          Eag Heof Hpast)|].
        split; [exact HA0| exact HA1].
    + split; [intros E; discriminate E|]. intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
      cbn. rewrite Emd. split; [reflexivity|]. unfold gz_used. cbn. rewrite Ex, Esk, Esk2. lia.
    + exact (ce_api g g1 None Hapi0 Ex Emd Efd Esz Ew Eout Edr Ehow Estrm Ejk Eag Heof0).
Qed.

Theorem gzclearerr_ok :
  gzclearerr_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame.
Proof.
  unfold gzclearerr_stmt, gz_contract, call_contract. intros f file Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Henv [Hf Ha0] Hlo Hsp Hfc.
  subst a0.
  pose proof Hlaws as (Lmi & Lstk & Lssep & _ & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & _).
  pose proof (Lmi _ _ _ _ _ _ _ Henv) as Hmi. pose proof (Lstk _ _ _ _ _ _ _ Henv) as Hst.
  assert (Hlo0 : 0 <= lo) by (destruct Hst as (? & _); lia).
  unfold gzio_pc, gzclearerr.
  destruct f as [g|].
  2: { (* NULL *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file. rewrite gret_mret. apply implM_ret.
    zstep. if_lit. zstep.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [split; [reflexivity| intros g E; discriminate E]|].
    split; [apply gz_step_same; lia|]. intros g E; discriminate E. }
  pose proof Hf as Hf0. destruct Hf as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead. subst file.
  pose proof (keep_intro _ Hzs) as KHzs. clear Hzs.
  pose proof (munch_refl [(addr (g_self g), addr (g_self g) + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold implM. apply impl_from_evt.
  zstep. br K.
  zstep. rewrite sx32_wz by lia. zstep. zstep. zstep. brf K2.
  2: zstep; zstep; zstep; brf K3.
  2: { (* neither reading nor writing: unchanged *)
    zstep. apply evt_done. ileave. unfold not_rw.
    replace (g_mode g =? GZ_READ) with false
      by (symmetry; apply Z.eqb_neq; unfold GZ_READ; intros E; apply K3; rewrite E; reflexivity).
    replace (g_mode g =? GZ_WRITE) with false
      by (symmetry; apply Z.eqb_neq; unfold GZ_WRITE; intros E; apply K2; rewrite E; reflexivity).
    cbv iota. apply implM_gret.
    apply evt_done. unfold gz_post. do 18 eexists. split; [reflexivity|].
    split; [exact Hfc|]. split; [exact Henv|]. split; [apply Lrefl|]. split; [apply keeps_nil|].
    split; [exact Hf0|]. split; [apply gz_step_same; lia|]. exact Hapi. }
  - (* writing: straight to gz_error's part *)
    assert (Ew0 : g_mode g = GZ_WRITE) by (apply mod64_int_eq_l in K2; [exact K2| lia| lia]).
    apply evt_done. ileave.
    replace (not_rw g) with false by (unfold not_rw; rewrite Ew0; reflexivity). cbv iota zeta.
    replace (g_mode g =? GZ_READ) with false by (rewrite Ew0; reflexivity). cbv iota.
    eapply (ce_tail g g m m c s lo);
      [exact Henv| exact KHzs| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hapi| right; exact Ew0| exact Hgok
      | exact Hnz| exact Hhi| exact Hlo| exact Hsp| exact Hfc
      | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
      | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
      | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
      | exact Heof| exact Hpast| right; reflexivity| exact Henv| apply Lrefl| exact MU| exact WM| exact Hmi| exact Hhead| exact Hfields].
  - (* reading: eof and past cleared first *)
    assert (Er0 : g_mode g = GZ_READ) by (apply mod64_int_eq_l in K3; [exact K3| lia| lia]).
    apply (rw_cells_merge_at _ _ _ 16 2) in Hhead. cbn [list_merge firstn skipn app cells_size csize Nat.add] in Hhead.
    zs0.
    apply (ce_split8z _ _ _ 16) in Hhead; try reflexivity. cbn [list_repl app] in Hhead.
    lazymatch goal with Hm : mem_inv psegs ?m1, MU : munch _ m ?m1, WM : wmono psegs m ?m1 |- _ =>
      destruct (Lown c s m m1 (owned (Some g)) sp tp lo Henv
                  ltac:(eapply munch_weaken; [|exact MU]; intros x [_ Hx];
                        unfold GzContracts.owned, gz_allocs, fp_of in Hx; cbn [map outside fst snd] in Hx;
                        destruct Hx as [Hx _]; cbn [outside]; split; [unfold GZ_STATE_SIZE in Hx; lia| exact I])
                  WM Hm) as [Henv1 Hfr1];
      apply evt_done; ileave;
      replace (not_rw g) with false by (unfold not_rw; rewrite Er0; reflexivity); cbv iota zeta;
      replace (g_mode g =? GZ_READ) with true by (rewrite Er0; reflexivity); cbv iota;
      eapply (ce_tail g (set_past 0 (set_eof 0 g)) m m1 c s lo);
        [exact Henv| exact KHzs| exact Hmem| exact Hz| exact Hdisj| exact Hrng| exact Hapi| left; exact Er0| exact Hgok
        | exact Hnz| exact Hhi| exact Hlo| exact Hsp| exact Hfc
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity
        | cbn; unfold in_int; lia| cbn; unfold in_int; lia| left; reflexivity| exact Henv1| exact Hfr1| exact MU| exact WM| exact Hm
        | exact Hhead| exact (fields_eofpast g inp outp nxt start skip ni no how eof past rst ao Hfields)]
    end.
Qed.

End GzClear.
