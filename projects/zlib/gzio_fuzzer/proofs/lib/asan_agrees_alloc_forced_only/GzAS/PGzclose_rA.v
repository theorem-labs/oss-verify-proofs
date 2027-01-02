(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzKeepA KitA WalkA RtCalleesA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzIA Require Import IA_Calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAS Require Import GzLeafA GzWalkAS.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzclose_rA () := KReplay.lz_vm "#$YFK47Corelib4Init5Logic2or02I!s@8eq00!s@,7Numbers7BinNums1Z00K!sD?2!sD=8positive!sKI1!sKG3C46Stdlib5Lists4List2In!ul29Datatypes4list!tO/!sF81!vT<!s@:eq01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface9ALLOC_RASI!t%h2Gz6GzDefs4gzst!xV/!u|23sum!sE>!vC%!sF>prod00I45stdpp9bitvector;definitions2bv!yb@N!z`4!t/,6option00!w:t3rtsI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00C!uu@7Z_to_bv!u8i3GzA<GzContractsA4TP_AC5!|'&6ZArith6BinInt1Z2le!sB<3add!u1A;bv_unsignedI!|7;!waj!zr,5g_err!s|s4Z_OK!s{s;Z_MEM_ERROR!t&s<Z_DATA!t'y;Z_BUF!t&&:!t&g4GzAS;PGzclose_rA8GzCloseR6gc_at!u9j!t546gc_rcw!v?s6g_self!#<%9x00C!#3B95Riscv7Prelude5bvmap!sl83and!|Kk3Lib6MState2MS!szm5Frame3mkR!#>J?3K!#7fB2!tbi6Common8PropExec7seg_rom!vdnImageA5asegs!s}m2FP4frm0!|z~!|z$3gcI!u+m4Step8rw_cellsI!ymmCells4cell00K!s}x1!~ol;!#<\,5keep!y,n4Exec3evt!y-~!y-$7gc_post!}_D1K!#Cr@1!#7m}valC!#6$68eq_ind_!#>Ri!#Ay38ERRNO_IV!xGm3Mem7mem_in!#D#i!#F9-ART!#82sstk!#:E+!#Mz$7ListDef6Forall00C!#Je;fst!sC=snd!uzt7rt_live!#O}64incl!#La<nat!#Jnu9rt_frames!#>+2Peano2le!v^>6length!sF23Nat3ad!v[u6rt_sp0!|]z9live_keep!t/m?GzLib!t2,;errno_cellA!t4m4KitA:keep_intro!t$r4!v2m!#A?3v_sltiu!#C,?1!#OT@9bv_!#OR$K!#T~C!sqBD!#RR%_obligation_1!#Q?<b2z!sC=ltb!#SgAbv_wrap!#9276!#92$!#6,l7ZBridgeBinr64!#R}'_lit!t3u6zr!t#$!#5;&9micromega;ZifyClasses7rew_iff!#B$h!#A%2gz_fn06!t'~0T!xl<6of_na!uwC5mkrel!sk34Znat5Nat2Z6inj_!#XY4!sH-9is_nonneg!tZ<>pow_po!sND2lt!{4=pow!#Ot74True00!s_<:pow!tG&!#:x;:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!xW$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#c1<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#Si=!uO%!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_sou!w]?bool!#gE-!sF81!t@A=!t@0C!zM<4f!#8Yw;!#<k%_b2z!#[]@3Sem5alu64K!sN@5Instr5aluop05!#\YH4sext!#?Dx9alu!uY%!v[m8StepFast;sf_evt_step!#66<eqb!vQHinstr08K!vQItree02!sSO1C!#mJX:fetch_word!{RB2!t0Z8is_ecallI!vFM!#cLBDecodeC:d!s-$_any!xov8sf_congTK!uoY>!#qE&result!#WIj!{k36v_addi!uwm4StepD!#Do'!#GY&add!~{N!ucz8alu!uen!vj6sltu!#6'D2w0!#7Vt:!tL%_b2z!v\~sltu!#4aM:!zt}ndi!#6W;4land!#HM<modulo!wIm!#nc%A!#MM-_wrap!{YN:!{Y~!vJ$!t,x4v_or!#3CqF!#3C6_r!vjN9!z4zalu_or!#iL~!#iL&exit!$0y73and!#luy3gzw!#@9<op!#^7lR?GzRead!tI+8rd_afte!$%Vs6g_mode!s}s7GZ_READ!v0l!#_1$6gzw_wz!#L<D6!wQ}5gz_er!t-~rd_okK!#V+<1!#VH75Fals!#h;4!sC%9!sC$!#^Pl!$1+/ho!$&es4LO!$1+t4GZIP!s{s8g_direct!w>83not!}hvsiz!}ht5s_ain!t{wtrm!z4veof!t{tx_hav!vxt3g_x!tyvnex!#bO=mul!x:vwan!{6t4g_fd!$F?u_z!$?Jt3s_zK!tyx1!s}y3!uxl!#A?-6msg_ok!ywtb_data!#33uou!#7,vjun!uzt7g_again!#Gj~oseR4gc_R!#]%;3sum!#Gkm!uR'Z_ERRNO!tEA2!#xb=!#Man!#fE'zr_land_lit!$X#=N!$NoB5bv_eq".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** The shadow granule bound of [a]. *)
Local Ltac hb a :=
  let Hb := fresh "Hb" in
  assert (Hb : 0 <= a ≫ 3 < 2 ^ 60)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia|];
        apply Z.div_lt_upper_bound; lia).

(** The (zero) shadow byte of [a] in memory [mm], from [acc] over the state block. *)
Local Ltac rd HACC mm a :=
  let SH := fresh "SH" in let RD := fresh "RD" in
  pose proof (acc_zero_byte mm _ _ a HACC ltac:(lia)
                ltac:(pose proof (Z.mod_pos_bound a 8 ltac:(lia)); lia) ltac:(lia)) as SH;
  pose proof (bytes_at_ov_read asegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** gzclose_r's four free sites (the returns after its calls of free) are allocation sites. *)
Lemma gc_site_o : In 0xa56f4 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gc_site_i : In 0xa5710 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gc_site_p : In 0xa5754 ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGzclose_rA ()) [] "##dAp%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q!s%4g002ES15Q!s%34!s+'!sO-jS16O1O1O1S17!s,%8!s6%!s$'S19!s71O1Q13!sk'5!s+75!s>7!s/+!t>+:!s,%;O1S1<!t=,=!s,%>O1S1?!tG1S1@O3g003OS1AQ12Q1@g003fS1B!s4$!te;9O1S1C!sr3DQ!s]3!u5/!sU4E!sU:!uX5!sD/8O1S1F!sj'G!s{1!t',H!t'7!t`/!s2+!si$S1I!sl7JQ!v#<!s%+!s_8K!tM:5!uI4!v{57O1S1LO1S1MO1S1N!s|,O!t95O1S1P!t;=!s2/OO1S1Q!sg7R!u]:!sj5!ts+FO1S1S!ss5!s{,T!wH@!s+%QO1S1U!sV%V!se1W!uK=!sP2X!u47!u7/UO!tk4Y!wfF!~L2!wN&S1Z!su3!s?'[!tWC!xi5!s>%L!sh'\O1S1]!s2%^!t39_Q!}R?!s8+^O1S1`O1S1a!sj5b!tw:!sp+!sZ6c!}d@!s%%`!s]3O1S1d!t;=5!sh4]!s\'e!sq7f!w#F!s_8g!ug@!wW5\!sa,hO1S1i!sy5j!tZ=!s/%!sZ6k!{yFh!s]3O1S1l!s_@!u?2!sq+;!sg,m!s|5!s?%n!vqC!s/+!si<o!|Z=!tn/!tt55Q!#:Q$!sm%p!t-9!sC%q!uw=!u%55Q!ss1S1r!sv3s!|T=5Q!sU5t!{c=!wI55Q1SO1S1u!sl1!sv/v!#4,?!vE2!sn+S1w!s,%x!st1y!v;@4Q!s]%!sZ1z!uH=!t+2{!vI:!s2/!u'24Q!#:Y$|O1S1}O1S1~!tP3!t-+20!~~F!s>+!sn>1!snI!u#+}!sa,2!sv73!un=!sy'!s_94!tW@!v^2!s5%|!sn5!sx/5!ws=!vA2Z!sW%6!sl77!x7@!s5$26O1S28O1S2!#E{1S2:!zr?!sU5;!zS=!sX%!#G=1O1S2<!#3P?4!vd1!s%%<!s`%=!sk,>!s~5?!#3DA!sZ7@!x4:!w:55Q!tM'S2A!s/'B!st1C!y&<!sP3!#Gk=!t=+!t4$S2EO!u&2F!y>?!sU5G!y#:!zm2=!s^1!sd'H!wsC!vs6I!sZ'@!|2@!#Kl1g004FQ12O1O3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3S2jO3S2kO3S2lO3S2mO3S2nO3S2oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3O3Q10Q11!vK$DQ1@O3Q!#Ni&Q2y!sE0E!sE3x!sE0H!sE3w!sE0J!sE3v!sE0K!sE3u!sE0P!sE3t!sE0R!sE3s!sE0T!sE3r!sE0W!sE3q!sE0X!sE3p!sE0Y!sE3o!sE0[!sE3n!sE0_!sE3m!sE0b!sE3l!sE0c!sE3k!sE0d!sE3j!sE0f!sE3i!sE0g!sE3h!sE0j!sE3g!sE0k!sE3f!sE0l!sE3e!sE0n!sE3d!sE0o!sE3c!sE0q!sE3b!sE0s!sE3a!sE0t!sE3`!sE0v!sE3_!sE0y!sE3^!sE0z!sE3]!sE0{!sE3\!sE/20!sE3[!sE01!sE3Z!sE03!sE3Y!sE04!sE3X!sE05!sE3W!sE07!sE3V!sE0:!sE3U!sE0;!sE3T!sE0<!sE3S!sE0?!sE3R!sE0@!sE3Q!sE0C!sE3P!sE0!#5l3O!sE0F!sE3N!sE0G!sE3M!sE0!#633L!sE0I!sE3KO3g004f!sG&1!uQ4J!sG$5@!s6%O2O3!s$~!s$$!tK+g005ZO3eo").
Qed.

Lemma gc_site_s : In 0xa577c ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gc_sp32 : forall (sp : word), 32 <= bv_unsigned sp -> bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32.
Proof.
  intros sp H. pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  apply unsigned_lit. lia.
Qed.

(** gzclose_r's result from close's result and the error read before gz_error (a read handle's error is Z_OK,
    Z_MEM_ERROR or Z_DATA_ERROR): the bits of 0xa3b7c..0xa3b94. *)
Definition gc_val (e : Z) (rr : Z + Z) : Z :=
  match rr with inr _ => Z_ERRNO | inl _ => if e =? Z_BUF_ERROR then Z_BUF_ERROR else Z_OK end.

Definition gc_rcw (rr : Z + Z) : word := match rr with inl _ => wz 0 | inr _ => gzw (-1) end.

(** close's result relation ([GzLibContractsA.close_rd_cspecA]'s). *)
Definition gc_closeR {St : Type} (rr : Z + Z) (_ : St) (m' : mem) (a0' : word) : Prop :=
  match rr with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end /\ errno_cellA m'.

Section GzCloseR.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (c : M St A) (k : A -> M St B), gbind gops c k = mbind c k.
Variable pc_of : gz_fn -> Z.
Variable stack_of : gz_fn -> Z.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable end_stack : Z.
Hypothesis Hpc : pc_of FGzclose_r = 0xa5664.
Hypothesis Hpc_e : pc_of FGz_error = 0x889f8.
Hypothesis Hcpc_f : cpc_of CFree = 0x58868.
Hypothesis Hcpc_c : cpc_of CClose = 0xc4860.
Hypothesis Hstk_i : 32 + end_stack <= stack_of FGzclose_r.
Hypothesis Hstk_f : 32 + cstack_of CFree <= stack_of FGzclose_r.
Hypothesis Hstk_e : 32 + stack_of FGz_error <= stack_of FGzclose_r.
Hypothesis Hstk_c : 32 + cstack_of CClose <= stack_of FGzclose_r.
Hypothesis Hstk_rt : 32 + RT_STACK <= stack_of FGzclose_r.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
(** What the gz layer owns is 8-aligned (malloc chunks; PGzlookOkA takes the same law). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
(** The read file's emptiness survives the client's frame (plain GzR/PCloseR's [rd_frame]). *)
Hypothesis Hrd_frame : forall c s s' m m' sp X fd, frame c s s' m m' sp X -> rd_eof s fd -> rd_eof s' fd.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variable fk_of : gz_fn -> nat.
Variable cr_of : gz_fn -> Z.
Variable lv_of : gz_fn -> nat.
(** gz_error's budget within gzclose_r's. *)
Hypothesis Hfk_e : (fk_of FGz_error <= fk_of FGzclose_r)%nat.
Hypothesis Hcr_e0 : 0 <= cr_of FGz_error.
Hypothesis Hcr_e : cr_of FGz_error <= cr_of FGzclose_r.
Hypothesis Hlv_e : (lv_of FGz_error <= lv_of FGzclose_r)%nat.
Hypothesis Hfree : free_specA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of.
Hypothesis HIEND : iend_specA gops end_stack addr zri iblocks env frame cl_live cl_frames RT nstep.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis HCLOSE : close_rd_cspecA gops addr env frame cl_live cl_frames RT nstep cpc_of cstack_of rd_eof.
(** errno's cell is the client's memory, which a call with no client writes keeps (GzEnvLaws' [law_client_keep];
    cl_push law 9). *)
Hypothesis Hclkeep : law_client_keep frame client.
Hypothesis Hcl_errno : forall c s sp, client c s sp (TP_A - 164) 4.

Local Notation env_A := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzf := (GzContracts.gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rd_after := (GzReadContracts.rd_after asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rd_ok := (GzReadContracts.rd_ok rd_eof).
Local Notation FRC4 s2 s1 s0 ra := [C8 s2; C8 s1; C8 s0; C8 ra].

Local Ltac laws :=
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).

(** errno's cell across a call with no client writes. *)
Lemma errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hlv_e Hfk_e lv_of fk_of client.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree asegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Lemma implMA_gbind : forall {A B : Type} (c0 : M St A) (k : A -> M St B) s Q cf,
  implMA asegs node nstep obsF c0 s (fun a s' cf' => implMA asegs node nstep obsF (k a) s' Q cf') cf ->
  implMA asegs node nstep obsF (gbind gops c0 k) s Q cf.
Proof using Hnobs gbind_mbind.
  intros A B c0 k s Q cf H. rewrite gbind_mbind.
  exact (implMA_bind asegs node nstep obsF obsF_sym' obsF_trans' Hnobs c0 k s _ Q cf H (fun a s' cf' H' => H')).
Qed.

Lemma implMA_gret : forall {A : Type} (a : A) s (Q : A -> St -> config -> Prop) cf, Q a s cf ->
  implMA asegs node nstep obsF (gret gops a) s Q cf.
Proof using gret_mret.
  intros A a s Q cf H. rewrite gret_mret.
  exact (implMA_ret asegs node nstep obsF (fun mo => conj eq_refl eq_refl) a s Q cf H).
Qed.

(** A runtime callee by its [call_contract_Au], with nothing after it in the model action. *)
Lemma implMA_callAu0 : forall {A : Type} (act : @M St A) s (Q : A -> St -> config -> Prop) pc stk fk cr lv O X K O'
    pre Bs R (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  unwind_ch m ra s0 sp ->
  env_A Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc asegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post asegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O'
                       R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) -> Q r s' cf') ->
  implMA asegs node nstep obsF act s Q cf.
Proof using.
  intros A act s Q pc stk fk cr lv O X K O' pre Bs R ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
         s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c lo Σ PMc cf HC Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr
         Hlv HA Hk.
  eapply implMA_mono; [exact (HC ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 F fc m c s lo Σ PMc cf Huw He Hp HB Hlo Hsp Hfc Hfd Hms HART Hcall Hceil
                               Hfk Hcr Hlv HA)|].
  exact Hk.
Qed.

(** ** The model, cut where the machine code meets its callees (plain GzR/PCloseR's) *)

(** gzclose_r once the buffers are gone: gz_error(state, Z_OK, NULL), free(path), close(fd), free(state). *)
Definition gc_tail (g : G) : M St (option G * Z) :=
  gbind gops (gz_error gops g Z_OK None) (fun g1 =>
  gbind gops (gfree gops (Some (fst (g_path g1)))) (fun _ =>
  gbind gops (c_close gops (g_fd g1)) (fun rr =>
  gbind gops (gfree gops (Some (g_self g1))) (fun _ =>
  gret gops (None, gc_val (g_err g) rr))))).

Lemma gc_model_z : forall (g : G) s Q cf, g_mode g = GZ_READ -> g_size g = 0 ->
  implMA asegs node nstep obsF (gc_tail g) s Q cf -> implMA asegs node nstep obsF (gzclose_r gops (Some g)) s Q cf.
Proof using Hnobs gbind_mbind gret_mret.
  intros g s Q cf Hm Hz H. unfold gzclose_r. rewrite Hm, Hz.
  replace (negb (GZ_READ =? GZ_READ)) with false by reflexivity. cbv iota.
  replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
  apply implMA_gbind. apply implMA_gret. exact H.
Qed.

Lemma gc_model_nz : forall (g : G) (pi po : ptr) (i : IS) s Q cf,
  g_mode g = GZ_READ -> g_size g <> 0 -> s_z (g_strm g) = ZInf i -> b_ptr (g_in g) = Some pi ->
  b_ptr (g_out g) = Some po ->
  implMA asegs node nstep obsF (gbind gops (gi_end gops i) (fun _ => gret gops tt)) s
    (fun _ s1 cf1 => implMA asegs node nstep obsF (gbind gops (gfree gops (Some po)) (fun _ => gfree gops (Some pi))) s1
       (fun _ s2 cf2 => implMA asegs node nstep obsF (gc_tail g) s2 Q cf2) cf1) cf ->
  implMA asegs node nstep obsF (gzclose_r gops (Some g)) s Q cf.
Proof using Hnobs gbind_mbind.
  intros g pi po i s Q cf Hm Hsz Ez Ein Eout H. unfold gzclose_r. rewrite Hm.
  replace (negb (GZ_READ =? GZ_READ)) with false by reflexivity. cbv iota.
  replace (negb (g_size g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hsz); reflexivity). cbv iota.
  rewrite Ez, Ein, Eout. cbv iota.
  apply implMA_gbind. apply implMA_gbind. exact H.
Qed.

(** ** Inside gzclose_r's frame *)

(** gzclose_r's world at memory [m1] and runtime state [Σ], what the gz layer owns being [O]: the caller's world (at
    the entry: [c], [s], [m], [Σ0]) framed below gzclose_r's frame, the runtime's invariant, and the live set's
    bookkeeping since the entry ([O0]). *)
Definition gcI (sp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 : rts RT) (O0 O : list (ptr * Z)) (Σ : rts RT)
    (st : St) (m1 : mem) : Prop :=
  env c st m1 O (wz (bv_unsigned sp + -32)) tp lo /\ frame c s st m m1 sp ERRNO_IV
  /\ mem_inv asegs m1 /\ ART RT Σ m1 /\ stk asegs m1 lo (bv_unsigned sp + -32)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O
  /\ errno_cellA m1.

(** At the frame push (the free stack lies above the image, so above errno's cell). *)
Lemma gcI_init : forall sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo ->
  munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> ART RT Σ m1 ->
  stk asegs m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp -> errno_cellA m -> 0x624000 <= lo ->
  gcI sp tp lo c s m Σ O O Σ s m1.
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  intros sp tp lo c s m Σ O m1 [Henv [Htp [Hlive [Hcl [Hcf Hbd]]]]] MU WM Hmi HART Hst Hlo Hec Hseg.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv) as (Hlo0 & _ & _).
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [| exact I]. lia. }
  pose proof (Lpush c s m m1 O sp (wz (bv_unsigned sp + -32)) tp lo Henv ltac:(rewrite gc_sp32 by lia; lia) MUo WM Hmi)
    as Henv1.
  destruct (Lown c s m m1 O sp tp lo Henv MUo WM Hmi) as [_ Hfr1].
  split; [exact Henv1|]. split; [exact (Lmono c s s m m1 sp sp [] ERRNO_IV Hfr1 (Z.le_refl _) (fun _ _ => I))|].
  split; [exact Hmi|]. split; [exact HART|]. split; [exact Hst|].
  split; [exact Hlive|]. split; [exact Hcl|]. split; [exact Hcf|]. split; [exact Hbd|].
  split; [reflexivity|]. split; [reflexivity|]. split; [apply live_keep_refl|].
  apply (errno_munch m m1 _ Hec MU WM). cbn [disjoint_from]. split; [unfold TP_A; lia| exact I].
Qed.

(** After a callee's return at gzclose_r's frame; the callee's client writes [Xc] lie within errno's cell. *)
Lemma gcI_call : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (Xc : list (Z * Z)),
  gcI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo ->
  frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> (forall x, outside ERRNO_IV x -> outside Xc x) ->
  ART RT Σ' m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gcI sp tp lo c s m Σ0 O0 O' Σ' st' m2.
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc
         (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & _)
         [He' [_ [Hl' [Hcl' [Hcf' Hbd']]]]] Hf' HXc HART' Hmi' Hst' Efr' Esp' Hlk' Hlo Hec'.
  laws.
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. cbn in R.
  pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  split; [exact He'|].
  split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hf (Lmono _ _ _ _ _ sp _ Xc ERRNO_IV Hf' ltac:(rewrite gc_sp32 by lia; lia)
                                               HXc))|].
  split; [exact Hmi'|]. split; [exact HART'|]. split; [exact Hst'|].
  split; [exact Hl'|]. split; [exact Hcl'|]. split; [exact Hcf'|]. split; [exact Hbd'|].
  split; [rewrite Efr'; exact Efr|]. split; [rewrite Esp'; exact Esp|].
  split; [exact (live_keep_trans _ _ _ _ _ _ _ Hlk Hlk')| exact Hec'].
Qed.

(** What the gz layer owns, up to a permutation. *)
Lemma gcI_perm : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  gcI sp tp lo c s m Σ0 O0 O Σ st m1 -> Permutation O O' -> gcI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using Hlaws client.
  intros sp tp lo c s m Σ0 O0 O O' Σ st m1 (He & Hf & Hmi1 & HART & Hst & Hl & Hcl & Hcf & Hbd & Efr & Esp & Hlk & Hec)
         HP.
  laws.
  split; [exact (Lperm _ _ _ _ _ _ _ _ HP He)|].
  split; [exact Hf|]. split; [exact Hmi1|]. split; [exact HART|]. split; [exact Hst|].
  split.
  { rewrite Forall_forall in Hl |- *. intros x Hx. apply Hl.
    eapply Permutation_in; [apply Permutation_sym; exact HP| exact Hx]. }
  split; [exact Hcl|]. split; [exact Hcf|].
  split; [rewrite <- (Permutation_length HP); exact Hbd|].
  split; [exact Efr|]. split; [exact Esp|].
  split; [exact (live_keep_perm_r _ _ _ _ _ _ HP Hlk)| exact Hec].
Qed.

Lemma gcI_envA : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gcI sp tp lo c s m Σ0 O0 O Σ st m1 -> tp = wz TP_A -> env_A Σ c st m1 O (wz (bv_unsigned sp + -32)) tp lo.
Proof using.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & _ & Hl & Hcl & Hcf & Hbd & _) Htp.
  exact (conj He (conj Htp (conj Hl (conj Hcl (conj Hcf Hbd))))).
Qed.

(** A callee's [call_ok] at gzclose_r's frame. *)
Lemma gcI_call_ok : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1,
  gcI sp tp lo c s m Σ0 O0 O Σ st m1 -> rt_sp0 RT Σ0 - STACK_WIN <= lo -> lo + 32 + RT_STACK <= bv_unsigned sp ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 ->
  call_ok RT Σ m1 (wz (bv_unsigned sp + -32)) lo.
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 (He & _ & _ & _ & Hst & _ & _ & _ & _ & _ & Esp & _) H0 H1 H2 H3.
  laws. pose proof (Lstk _ _ _ _ _ _ _ He) as (Hlo0 & _ & _).
  unfold RT_STACK in H1. unfold call_ok.
  rewrite gc_sp32 by lia.
  split; [exact Hst|]. split; [rewrite Esp; exact H0|]. split; [unfold RT_STACK; lia|]. split; [lia|].
  replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia. rewrite Z.mod_add by lia. exact H3.
Qed.

(** The state block: addressable, below the stack, a live chunk. *)
Lemma gcI_self : forall sp tp lo c s m Σ0 O0 O (Σ : rts RT) st m1 (p : ptr),
  gcI sp tp lo c s m Σ0 O0 O Σ st m1 -> In (p, GZ_STATE_SIZE) O ->
  acc asegs m1 (addr p) 248 /\ 0 < addr p /\ addr p + 248 <= rt_sp0 RT Σ - STACK_WIN
  /\ In (addr p, GZ_STATE_SIZE) (rt_live RT Σ).
Proof using Hlv_e Hfk_e lv_of fk_of AF.
  intros sp tp lo c s m Σ0 O0 O Σ st m1 p (_ & _ & _ & HART & _ & Hl & _) Hin.
  rewrite Forall_forall in Hl. pose proof (Hl _ Hin) as HinL. cbn [fst snd] in HinL.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART HinL) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART HinL) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe. split; [exact Hacc|]. split; [exact Hp0|]. split; [lia| exact HinL].
Qed.

(** gzclose_r's world, its frame across a callee, from the callee's post. *)
Lemma gc_ret : forall sp tp lo c s m Σ0 O0 O O' (Σ Σ' : rts RT) st st' m1 m2 (rao s0o s1o s2o : word)
    (Xc : list (Z * Z)),
  gcI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  ART RT Σ' m2 -> mem_inv asegs m2 -> stk asegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gcI sp tp lo c s m Σ0 O0 O' Σ' st' m2 /\ rw_cells asegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao).
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR He Hf HXc HXf HART Hmi Hst Efr Esp Hlk
         Hlo Hec2.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gc_sp32; lia).
  split; [exact (gcI_call sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc HI He Hf HXc HART Hmi Hst Efr Esp Hlk Hlo Hec2)|].
  apply (rw_cells_agree asegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
    [exact Hf| rewrite Es; lia| apply HXf; cbn [cells_size csize Nat.add Z.of_nat] in Hx; lia].
Qed.

(** At a callee's entry [pcc] from gzclose_r's frame (return address [rac]): the state block in s0, s1 [s1v], s2
    [s2v], the arguments [Pa] of a0..a2; what the gz layer owns [O]; the budget so far [Bud]; the head [hd] and
    what else the rest needs of memory [Pm]. *)
Definition gc_atX (rac pcc : Z) (Pa : word -> word -> word -> Prop) (s1v s2v : word) (A : Z)
    (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = entry_st (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
           s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc pcc m1
    /\ Pa a0 a1 a2 /\ frm0 fc /\ gcI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells asegs m1 A hd /\ Pm m1.

(** At [pc] inside gzclose_r (not a callee's entry): the same, with a0 as [Pa0] says. *)
Definition gc_atP (pc : Z) (Pa0 : word -> Prop) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pc) fc None m1 (seg_rom asegs)
    /\ Pa0 a0 /\ frm0 fc /\ gcI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells asegs m1 A hd /\ Pm m1.

(** At a callee's return [rac] to gzclose_r's frame (memory [m1] at the call): the world carried across, the kept
    regions [K] unchanged since [m1], and the callee's result [P] of the memory and a0. *)
Definition gc_atR (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz rac) fc None m2 (seg_rom asegs)
    /\ frm0 fc /\ gcI sp tp lo c s m Σ0 O0 O Σ st m2
    /\ rw_cells asegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ keeps asegs K m1 m2 /\ P m2 a0.

(** A callee's post at gzclose_r's frame, as [gc_atR]. *)
Lemma gc_after : forall {T : Type} (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (O' : T -> list (ptr * Z))
    (Xc K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (R : T -> St -> mem -> word -> Prop) (r : T) ms,
  ret_pc (wz rac) = wz rac -> lo + 32 <= bv_unsigned sp ->
  gcI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r) ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  (forall m2 a0, frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> R r st' m2 a0 -> errno_cellA m2) ->
  gz_post asegs (env_A Σ') frame (wz rac) (wz (bv_unsigned sp + -32)) gp tp (wz A) s1v s2v s3 s4 s5 s6 s7 s8 s9 s10 s11
    c st m1 lo Xc K O' R r st' ms ->
  rt_after_f RT Σ' (bv_unsigned (wz (bv_unsigned sp + -32))) lo m1 (ms_mem ms) ->
  gc_atR rac s1v s2v A O0 (O' r) K sp gp tp lo c s m m1 Σ0 Σ' st' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 (R r st')
    ms.
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  intros T rac s1v s2v A O0 O O' Xc K sp gp tp lo c s st st' m m1 Σ0 Σ Σ' rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 R
         r ms Erac Hlo HI FR Efr Esp Hlk HXc HXf HE Hpost Haft.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gc_sp32; lia).
  destruct Hpost as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                     -> & Hfc2 & Henv2 & Hfr2 & Hkp2 & HR).
  destruct Haft as (HART2 & Hmi2 & Hstk2). rewrite Es in Hstk2.
  change (ART RT Σ' m2) in HART2. change (mem_inv asegs m2) in Hmi2.
  change (stk asegs m2 lo (bv_unsigned sp + -32)) in Hstk2.
  destruct (gc_ret sp tp lo c s m Σ0 O0 O (O' r) Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR Henv2 Hfr2 HXc HXf HART2 Hmi2
              Hstk2 Efr Esp Hlk Hlo (HE m2 b0 Hfr2 HR)) as (HI2 & FR2).
  unfold gc_atR. exists m2, u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F2, fc2.
  rewrite Erac. split; [reflexivity|].
  split; [exact Hfc2|]. split; [exact HI2|]. split; [exact FR2|]. split; [exact Hkp2| exact HR].
Qed.

(** ** gzclose_r's post *)

(** The statement's result relation, for the handle [f] at [file]. *)
Definition gc_R (f : option G) (file : Z) : option G * Z -> St -> mem -> word -> Prop :=
  fun r s' m' a0' => a0' = gzw (snd r) /\ - 2 ^ 63 <= snd r < 2 ^ 63 /\ rd_after file (fst r) s' m'
                     /\ (forall g, f = Some g -> g_mode g = GZ_READ -> fst r = None) /\ errno_cellA m'.

Definition gc_post (Σ' : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem)
    (lo : Z) (f : option G) (file : Z) (r : option G * Z) (s' : St) : machine_state -> Prop :=
  fun ms' => gz_post asegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV []
               (fun r => owned (fst r)) (gc_R f file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogue at 0xa3b98: ra, s0..s2 back, the frame popped, the return. *)
Lemma gc_exit : forall (f : option G) (file : Z) (r : option G * Z) (O0 : list (ptr * Z)) (Σ0 Σ : rts RT)
    (rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  gcI sp tp lo c s m Σ0 O0 (owned (fst r)) Σ st m1 ->
  rw_cells asegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  gc_R f file r st m1 a0 -> frm0 fc -> lo + 32 <= bv_unsigned sp ->
  evt asegs (gc_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r st)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0xa5798) fc None m1 (seg_rom asegs)).
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  intros f file r O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0
         a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 F fc Henv0 Htp
         (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _) FR HR Hfc Hlo.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gc_sp32; lia).
  pose proof (stk_of_rw_cells asegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
  change (Z.of_nat 32) with 32 in Hsfr. replace (bv_unsigned sp + -32 + 32) with (bv_unsigned sp) in Hsfr by lia.
  pose proof (keep_intro _ Hsfr) as Ksfr. clear Hsfr.
  pose proof (keep_intro _ HR) as KR. clear HR.
  pose proof (keep_intro _ Henv1) as Kenv1. clear Henv1.
  pose proof (keep_intro _ HART1) as KART. clear HART1.
  pose proof (keep_intro _ Hstk1) as Kstk. clear Hstk1.
  do 6 zstep.
  unfold keep in Ksfr, KR, Kenv1, KART, Kstk.
  apply evt_done. split.
  - unfold gz_post. do 18 eexists. split; [reflexivity|]. split; [exact Hfc|].
    split; [split; [eapply (Lpop c st m1 _ sp _ tp lo s m _ Kenv1 Henv0); [rewrite Hs32; lia| rewrite Hs32; exact Ksfr]
                   | split; [exact Htp| split; [exact Hlive1| split; [exact Hcl1| split; [exact Hcf1| exact Hbd1]]]]]|].
    split; [exact Hfr1|]. split; [apply keeps_nil| exact KR].
  - split; [exact KART|]. split; [exact Hmi1|].
    apply (stk_merge asegs m1 lo (bv_unsigned sp + -32) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** ** The walk *)

(** NULL, or a handle not reading: Z_STREAM_ERROR, nothing touched. *)
Lemma gcA_wexit : forall (f : option G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 -> rd_ok f s ->
  errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g -> g_mode g <> GZ_READ) ->
  evt asegs (gc_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0xa5664 m).
Proof using Hlv_e Hfk_e lv_of fk_of AF Hzri Hzrd Hlaws client.
  intros f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Henv [Hf Ha0] Hrok Hec Hlo Hfc HART Hcall Hapi Hnr.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x624000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB asegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv asegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kf, Kenv, KART, Kec.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  assert (Hk1 : keeps asegs (fp_of addr (owned f)) m m1).
  { apply (disj_all_keeps asegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  pose proof (gcI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof HI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hec1).
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  destruct f as [g|].
  2:{ (* NULL *)
    destruct Kf as [Hfile _]. cbn in Hfile. subst file.
    zstep. if_lit.
    apply (gc_exit None 0 (None, Z_STREAM_ERROR) (owned None) Σ Σ ra s0 s1 s2 sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11
             c s s m m1 lo); [exact Henv0| exact Htp| exact HI| exact FR| | exact Hfc| lia].
    unfold gc_R. cbn [fst snd].
    split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity]|].
    split; [unfold Z_STREAM_ERROR; lia|].
    split; [split; [exact I| split; intros g' E; discriminate E]|].
    split; [intros g' E; discriminate E| exact Hec1]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m1 file g Kf
                (proj1 (Hapi g eq_refl)) Hk1) as Hf1.
  pose proof Hf1 as Hf2. destruct Hf2 as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  unfold GZ_STATE_SIZE in Hhi. cbn in Hfile. subst file. gz_ok_parts Hgok.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  unfold gz_head in Hhead.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  specialize (Hnr g eq_refl).
  (* beqz s0: a handle *)
  zstep. br K.
  (* the shadow base; the check on mode passes; mode, not GZ_READ *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep. brf K2.
  2: { exfalso. apply Hnr. apply mod64_int_eq_l in K2; [|lia|lia]. unfold GZ_READ. exact K2. }
  apply (gc_exit (Some g) (addr (g_self g)) (Some g, Z_STREAM_ERROR) (owned (Some g)) Σ Σ ra s0 s1 s2 sp gp tp s3 s4 s5
           s6 s7 s8 s9 s10 s11 c s s m m1 lo); [exact Henv0| exact Htp| exact HI| exact FR| | exact Hfc| lia].
  unfold gc_R. cbn [fst snd].
  split; [rewrite gzw_wz; first [reflexivity | apply bv_eq; vm_compute; reflexivity]|].
  split; [unfold Z_STREAM_ERROR; lia|].
  split; [split; [exact Hf1| split; [exact (api_er _ Hapi)| exact Hrok]]|].
  split; [intros g' E Hm'; injection E as <-; contradiction| exact Hec1].
Qed.

(** From gzclose_r's entry, a reading handle: the frame pushed, s0 := the state block, the shadow base in s1, mode and
    size read behind their checks; to the test on size (0xa3acc). *)
Lemma gcA_w0 : forall (g : G)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> g_mode g = GZ_READ -> 0 <= g_size g < 2 ^ 31 ->
  env_A Σ c s m (owned (Some g)) sp tp lo ->
  rw_cells asegs m (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  evt asegs (fun ms => gc_atP 0xa56cc (eq (wz (g_size g))) (wz 2147450880) s2 (addr (g_self g)) (owned (Some g))
                         (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 True
                         (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
                         (keeps asegs (fp_of addr (owned (Some g))) m) ms)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0xa5664 m).
Proof using Hlv_e Hfk_e lv_of fk_of AF Hlaws client.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hmd Hsz Henv Hhead Hlo HART Hcall Hfc Hec.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x624000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hssep as Hss. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. unfold GZ_STATE_SIZE in HsA.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB asegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv asegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Khead, Kec.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps asegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps asegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (Hhead1 : rw_cells asegs m1 (addr (g_self g))
                     (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)).
  { eapply (rw_cells_transport asegs _ m m1); [exact Khead| exact MU| exact WM|].
    unfold head_cells. rewrite gz_head_size. cbn [disjoint_from]. split; [lia| exact I]. }
  pose proof (gcI_init sp tp lo c s m Σ _ m1 Kenv MU WM Hmi1 HART1 Hst ltac:(lia) Kec Hseg) as HI.
  pose proof (af_client_consts RT AF Σ m1 HART1) as (G1 & G2 & _ & _).
  unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, SHB in G1, G2.
  pose proof (af_acc_live RT AF Σ m1 _ _ HART1 Hin) as (_ & Hacc).
  pose proof (af_live_range RT AF Σ m1 _ _ HART1 Hin) as (Hp0 & Hpe & _).
  unfold GZ_STATE_SIZE in Hacc, Hpe.
  rd Hacc m1 (addr (g_self g) + 24). hb (addr (g_self g) + 24).
  rd Hacc m1 (addr (g_self g) + 40). hb (addr (g_self g) + 40).
  pose proof Hhead1 as Hh. unfold head_cells, gz_head in Hh. rewrite Hmd in Hh. unfold GZ_READ in Hh.
  pose proof (keep_intro _ Hhead1) as Khead1. clear Hhead1.
  (* beqz s0: a handle *)
  zstep. br K.
  (* the shadow base; the check on mode passes; mode = GZ_READ *)
  do 8 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  do 3 zstep. first [if_lit | brf K2].
  (* the check on size passes; size *)
  do 5 zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  unfold keep in Khead1.
  apply evt_done. unfold gc_atP. do 19 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact I|].
  split; [exact FR|]. split; [exact Khead1| exact Hk1].
Qed.

(** From the test on size, size <> 0: a0 := the stream; jal inflateEnd. *)
Lemma gcA_wI : forall (g : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  g_size g <> 0 -> 0 <= g_size g < 2 ^ 31 ->
  gc_atP 0xa56cc (eq (wz (g_size g))) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt asegs (gc_atX 0xa56d8 0xacb98 (fun a0 _ _ => a0 = wz (A + 136)) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0
               Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of.
  intros g A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms Hsz Hszr
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. br K.
  do 2 zstep.
  unfold keep in KI, Khd.
  apply evt_done. unfold gc_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** From the test on size, size = 0: on to 0xa3b10. *)
Lemma gcA_wZ : forall (g : G) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  g_size g = 0 ->
  gc_atP 0xa56cc (eq (wz (g_size g))) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt asegs (gc_atP 0xa5710 (fun _ => True) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4
               s5 s6 s7 s8 s9 s10 s11 Bud hd Pm) ms.
Proof using.
  intros g A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms Hsz
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & <- & Hfc &
          HI & HB & FR & Hhd & Hpm).
  rewrite Hsz.
  pose proof (keep_intro _ HI) as KI. clear HI.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  zstep. if_lit.
  unfold keep in KI, Khd.
  apply evt_done. unfold gc_atP. do 19 eexists. split; [reflexivity|].
  split; [exact I|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** A callee's return as a point inside gzclose_r, the head kept. *)
Lemma gc_RtoP : forall (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) (Bud : Prop) (hd : list cell)
    (Pm : mem -> Prop) ms,
  In (A, kb) K -> A + Z.of_nat (cells_size hd) <= kb -> rw_cells asegs m1 A hd ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR rac s1v s2v A O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  gc_atP rac (fun _ => True) s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    hd Pm ms.
Proof using Hlv_e Hfk_e lv_of fk_of.
  intros rac s1v s2v A O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P Bud hd Pm
         ms HK Hkb Hhd HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & _).
  unfold gc_atP. exists m2, (wz rac), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [reflexivity|]. split; [exact I|]. split; [exact Hfc|]. split; [exact HI|]. split; [exact HB|].
  split; [exact FR|]. split; [|exact (HPm m2 Hk)].
  apply (rw_cells_agree asegs m1 m2 _ _ Hhd). eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia].
Qed.

(** From inflateEnd's return (0xa3ad8): out's check passes; a0 := out; jal free. *)
Lemma gcA_aI : forall (g : G) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells asegs m1 (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0xa56d8 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt asegs (gc_atX 0xa56f4 0x58868 (fun a0 _ _ => a0 = wz outp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of AF.
  intros g O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hhead HPm HB Hat.
  pose proof (gc_RtoP 0xa56d8 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms HK
                ltac:(unfold head_cells; rewrite gz_head_size; change (Z.of_nat 136) with 136; lia)
                Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gcI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 56). hb (addr (g_self g) + 56).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gc_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(out)'s return (0xa3af4): in's check passes; a0 := in; jal free. *)
Lemma gcA_aO : forall (g : G) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells asegs m1 (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0xa56f4 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt asegs (gc_atX 0xa5710 0x58868 (fun a0 _ _ => a0 = wz inp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of AF.
  intros g O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hhead HPm HB Hat.
  pose proof (gc_RtoP 0xa56f4 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms HK
                ltac:(unfold head_cells; rewrite gz_head_size; change (Z.of_nat 136) with 136; lia)
                Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gcI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 48). hb (addr (g_self g) + 48).
  pose proof Hhead2 as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gc_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From 0xa3b10 (the buffers gone): err's check passes; s2 := err; gz_error(state, Z_OK, NULL).  What the gz layer
    owns is reordered for gz_error's statement (the message, then the path). *)
Lemma gcA_w10 : forall (g : G) (O0 : list (ptr * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m : mem)
    (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop) (Pa0 : word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> - 2 ^ 31 <= g_err g < 2 ^ 31 ->
  gc_atP 0xa5710 Pa0 (wz 2147450880) s2v (addr (g_self g)) O0
    ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) sp gp tp lo c s m Σ0 Σ st
    rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt asegs (gc_atX 0xa5738 0x889f8 (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
               (wz 2147450880) (wz (g_err g)) (addr (g_self g)) O0
               ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
               sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of AF Hlaws client.
  intros g O0 sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp start skip
         how eof past rst pad0 pad1 Pm Pa0 ms HA0 HA1 Herr0
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc &
          HI & HB & FR & Hhd & Hpm).
  destruct (gcI_self sp tp lo c s m Σ0 O0 _ Σ st m1 (g_self g) HI ltac:(left; reflexivity)) as (Hacc & _ & _ & _).
  pose proof (gcI_perm sp tp lo c s m Σ0 O0 _ ((g_self g, GZ_STATE_SIZE) :: msg_allocs g
                ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)]) Σ st m1 HI
                (perm_skip _ (Permutation_cons_append (msg_allocs g) _))) as HI'.
  rd Hacc m1 (addr (g_self g) + 120). hb (addr (g_self g) + 120).
  pose proof Hhd as Hh. unfold head_cells, gz_head in Hh.
  pose proof (keep_intro _ Hhd) as Khd. clear Hhd.
  pose proof (keep_intro _ HI') as KI. clear HI HI'.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  do 4 zstep.
  unfold keep in Khd, KI.
  apply evt_done. unfold gc_atX. do 18 eexists. split; [reflexivity|].
  split; [split; [reflexivity| split; reflexivity]|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Khd| exact Hpm].
Qed.

(** The head as gz_error leaves it for gzclose_r: x.have [h], the error [e], no message. *)
Definition gc_hde (g : G) (h e nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) : list cell :=
  gz_head h nxt (x_pos (g_x g)) (g_mode g) (g_fd g) (addr (fst (g_path g))) (g_size g) (g_want g) inp outp
    (g_direct g) how start eof past (g_level g) (g_strategy g) rst skip (g_seek g) e 0 (pad0_14 g pad0) pad1.

Lemma gc_hde_size : forall g h e nxt inp outp start skip how eof past rst pad0 pad1,
  cells_size (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) = 136%nat.
Proof using. intros. unfold gc_hde. apply gz_head_size. Qed.

(** What the gz layer owns, restated. *)
Lemma gcI_eqO : forall sp tp lo c s m Σ0 O0 O O' (Σ : rts RT) st m1,
  O = O' -> gcI sp tp lo c s m Σ0 O0 O Σ st m1 -> gcI sp tp lo c s m Σ0 O0 O' Σ st m1.
Proof using. intros. subst. assumption. Qed.


(** The path (a NUL-terminated string in a kept region) at a later memory. *)
Lemma gc_path_keeps : forall (m1 m2 : mem) (K : list (Z * Z)) (P : Z) (path : list Z),
  GzContracts.cstr asegs m1 P path -> In (P, P + (zlen path + 1)) K -> keeps asegs K m1 m2 ->
  GzContracts.cstr asegs m2 P path.
Proof using Hlv_e Hfk_e lv_of fk_of.
  intros m1 m2 K P path [Hb Hf] Hin Hk. split; [|exact Hf].
  apply (bytes_at_agree asegs m1 m2 _ _ Hb).
  eapply keeps_agree_iv; [exact Hk| exact Hin| lia|].
  unfold gz_bytes, zlen. rewrite length_map, length_app. cbn [length]. lia.
Qed.

(** From gz_error's return (0xa3b38): path's check passes; a0 := path; jal free. *)
Lemma gcA_aE : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  (forall m2 a0, P m2 a0 ->
     rw_cells asegs m2 (addr (g_self g)) (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0xa5738 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt asegs (gc_atX 0xa5754 0x58868 (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) s2v
               (addr (g_self g)) O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of AF.
  intros g h e O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HP HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  pose proof (HP m2 a0 Hr) as Hhead2. pose proof (HPm m2 Hk) as Hpm2. clear Hr.
  destruct (gcI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 32). hb (addr (g_self g) + 32).
  pose proof Hhead2 as Hh. unfold gc_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  do 2 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gc_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(path)'s return (0xa3b54): fd's check passes; a0 := fd; jal close. *)
Lemma gcA_aP : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb -> - 2 ^ 31 <= g_fd g < 2 ^ 31 ->
  rw_cells asegs m1 (addr (g_self g)) (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0xa5754 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt asegs (gc_atX 0xa5770 0xc4860 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp
               tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of AF.
  intros g h e O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hfd Hhead HPm HB Hat.
  pose proof (gc_RtoP 0xa5754 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
                Bud (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm ms HK
                ltac:(rewrite gc_hde_size; change (Z.of_nat 136) with 136; lia) Hhead HPm HB Hat)
    as (m2 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & _ & Hfc & HI &
        _ & FR & Hhead2 & Hpm2).
  destruct (gcI_self sp tp lo c s m Σ0 O0 O Σ st m2 (g_self g) HI Hself) as (Hacc & _ & _ & _).
  rd Hacc m2 (addr (g_self g) + 28). hb (addr (g_self g) + 28).
  pose proof Hhead2 as Hh. unfold gc_hde, gz_head in Hh.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 5 zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gc_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From close's return (0xa3b70): s1 := close's result; a0 := the state block; jal free. *)
Lemma gcA_aC : forall (g : G) (h e : Z) (rr : Z + Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z)
    (sp gp tp : word) (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) ms,
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells asegs m1 (addr (g_self g)) (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps asegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0xa5770 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 (gc_closeR rr st) ms ->
  evt asegs (gc_atX 0xa577c 0x58868 (fun a0 _ _ => a0 = wz (addr (g_self g))) (gc_rcw rr) s2v (addr (g_self g)) O0 O sp
               gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of.
  intros g h e rr O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp
         outp start skip how eof past rst pad0 pad1 Pm ms HK Hkb Hhead HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  assert (Hhead2 : rw_cells asegs m2 (addr (g_self g)) (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree asegs m1 m2 _ _ Hhead). rewrite gc_hde_size. change (Z.of_nat 136) with 136.
    eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia]. }
  pose proof (HPm m2 Hk) as Hpm2.
  destruct Hr as [Hr _].
  assert (Ea0 : a0 = gc_rcw rr) by (destruct rr as [v|v]; cbn [gc_rcw]; [destruct Hr as [_ E]; exact E| exact Hr]).
  subst a0. clear Hr.
  pose proof (keep_intro _ Hhead2) as Kh. clear Hhead2 Hhead.
  pose proof (keep_intro _ HI) as KI. clear HI.
  do 3 zstep.
  unfold keep in Kh, KI.
  apply evt_done. unfold gc_atX. do 18 eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Hfc|]. split; [exact KI|]. split; [exact HB|].
  split; [exact FR|]. split; [exact Kh| exact Hpm2].
Qed.

(** From free(state)'s return (0xa3b7c): gzclose_r's result from close's (s1) and the old error (s2), then the
    epilogue.  A read handle's error is Z_OK, Z_MEM_ERROR or Z_DATA_ERROR, so the result is close's: 0, or -1. *)
Lemma gcA_aS : forall (g : G) (file : Z) (rr : Z + Z) (O0 : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) ms,
  env c s m O0 sp tp lo -> tp = wz TP_A -> lo + 32 <= bv_unsigned sp ->
  g_err g = Z_OK \/ g_err g = Z_MEM_ERROR \/ g_err g = Z_DATA_ERROR \/ g_err g = Z_BUF_ERROR ->
  gc_atR 0xa577c (gc_rcw rr) (wz (g_err g)) (addr (g_self g)) O0 [] K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3
    s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt asegs (gc_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) file
               (None, gc_val (g_err g) rr) st) ms.
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  ltac2:(KReplay.run1z (kr_t_PGzclose_rA ()) [] "#4k@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0075p,3ptrp,2DSp,2ISO3S10g000dS11g008LS12Q11Q11O2g008kS13g009KS14!sc%!sA$S15O1Q13Q14!sT'S16O1g009kS17g00:NS18g001`S19Q!s%1g002jS1:O1O1S1;O1S1<!s2%=O1S1>O1S1?O1S1@Q!s%&1p,2Clp,2StQ1@g00:lS1AQ17Q18Q!sc%O1pB1000S1BQ1Bg00;NS1Cp,2RTO1Q!s0+!sj'!s%IBQ1@p-0!t$%!s+%g00<cS1Dp,3envfEfDfCfKfIfGfFO7g000JS1EQ1@fHg00=jS1FQ1?g00>PO2O3g00?lS1Gg00@HS1H!sL$1BS1IQ1=O!w=%@eS1JQ1?fKO2!s7$AOS1KQ1EQ!wl$AiS1L!x93fQO4S1Mg00C?S1NO3Q!sX'Q!s<$DTS1O!s<4F0S1PO3!s9/GMS1QO3O2!tJ&HiQ1I!w~,ES1RQ!s%09!s24!s++!s/+!xY&SO1S1T!s2%U!s,%V!x&%O1S1W!s1'!s$,S1Xg00JPS1YfPO1Q!vj$Q!ut6RO4O2p,4addrg00KnS1Z!sK81fOg004FS1[Q15O1S1\fNfMfLfKfJfIfHfGfF!xD&BfAf@f?f>f=f<f;f:f9f8f7f6f5f4OQg00MES1]!y=$BQ1]!yL'!s/~!s/Gg00M_!|#$!w6$^Q1@O2S1_Q1_!sM$!|C%!|y$`O1S1aQ1ag00NKS1b!xx$DfGg00NfS1cg00P:S1d!w@'XO2S1e!s4'HQ!zf%`!y@$QNS1f!t#&gO2S1hO2f_f^!vb%!sZ%!wi&Q!wd6eO4O1O2Q1YfcO1!w93!xi=eO4O2fQfPfO!x805f4f3f2OOf1Q1ef0g00QlS1iQ1@O1S1jfAg00RNS1kg00SlS1lO1O7O3Q1bg00UCS1mf0O1!s5%VUS1nf`f^f]f\f[fZfXfbQ1\fWfVfAO<!sL%X9S1oQ1lfAQ1hg003fS1pg00YQS1qg00ZhS1rfRO1Q1pQ1qQ1rfS!s3/T!s3/UO1Q1[Q1qO1O3!s$&4!t6%\?S1sQ1lfafYfAO4fHfAf=!}i%!s$%i202fcpB0120O2i211F!s3$1O2i222t6!s4$!sO$32t5!s4$3O2i242t4!s4$4O2i252t3!s4$5O2i262a7!s4$6O2i272a!sl%7O2i282a!sl%8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a2!s4$;O2i2<2a1!s4$<O2i2=2a0!s4$=O2i2>2t!sP%>O2i2?2t!sP%?O2i2@2t!sP%@O2i2A2m!sP%Ag00]ZS1tQ1lg00^mS1ufFfD!y2&!~2;!yH%Lg00`US1vQ10fTO2fSg00a7S1wQ1AQ10O1S1xQ11Q1i!s4&yg00aWS1z!zW7TO4fRO2O4fEOIf6O3f0!#3-~!#3-SQ!~q,a!s%$!~\'IQ1cQ1dQ!~G5bO2Q!~:%{O2faf`!~:Jg!~:,e!~:Og!~:$SfR!~>2!~:3Q1jfAQ1kQ!}{-Q!}v+Q1nfbf`f_!}u&ZfdQ1\fYfX!}q&Q!}l+{!}C?!s3'V!s3/W!}]:Q!}X%cf[!}X$J!}X3!zm$0!s-&1!s-&!s>'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:O!|i+!s-$<!s-&=O!|W+!s-$?!s-&@O2!zE~!zEK!zNCJ!zN<c!zN+|O2fbfa!zNJh!zN,f!zNOhO4S1}O2fT!zS4!zQ7B!zQ@c!|O$!zS%[feQ1\fZfYfB!zQ/BQ1|!zDL!s3'X!zQAdf\fBO4fKfB!zQ~!zQ\Q1tQ1lQ1ufJfH!w,&!#Br:!wC%PQ!#7Y$XO2fWQ1wQ!#7L%yQ!#7?8XO4fVO2O4fIOIf:!#7?$!{f~!{fcL!{f<e!{f+~O2fdfc!{fJj!{f,h!{fOjO4O2fVfU!{g2!{c7D!{c@efc!}f$`f_f]fgQ1\f\f[fD!{c/DQ1~!{I?!s3'Y!s3/Z!{cAff^fDO4fMfD!{c~!{cV!z=~!z=bM!z=<f!z='20O2fefdfA!z=Hk!z=,i!z=Ok!z=$W!z?4!z=7E!z=@f!|;$!z?%^fhQ1\f]f\fE!z=/EQ20!z0L!s3'[!z=Agf_fEO4fNfE!z=~!z=T!#6r+NfL!w#&!#Rn:!w=%T!#6r%\O2f[!#6rE\O4fZO2O4fMOIf>!#6r~!#6rG!{R:O!{R<h!{R+1O2fgfffC!{RHm!{R,k!{ROm!{R$YfX!{V2!{R7G!{R@hff!}R$cfbf`fjQ1\f_f^fG!{R/GQ2!{8@!s3'\!s3/]!{RAifafGO4fPfG!{R~!{RN!z+~!z+YP!z+<i!z++2O2fhfgfDf@!z+Fn!z+,l!z+On!z+$Z!z-4!z+7H!z+@i!|&$!z-%afkQ1\f`f_fH!z+/HQ22!ywL!s3'^!z+AjfbfHO4fQfH!z+~!z+L!#6P+RfPf[!vy$O!#bH9!w7%X!#6P%`O2f_!#6PE`O4f^O2O4fQOIfB!#6P~!#6P>!{A:R!{A<k!{A+3O2fjfifFfB!{AFp!{A,n!{AOpO4S24O2!#`F%!{H/!{D7J!{D@kfi!}D$ffefcfmQ1\fbfafJ!{D/JQ23!{&?!s3'_!s3/`!{DAlfdfJO4fSfJ!{D~!{DF!yv~!yvPS!yv<l!yv+5O2fkfjfGfCf?!yvDq!yv,o!yvOqO4O2!#g='!yu,!ys7K!ys@l!{t$!yu%dfnQ1\fcfbfK!ys/KQ25!yfL!s3'a!ysAmfefKO4fTfK!ys~!ysD!#61+VfT!#Xf%!#a14!#69$!w1%\!#61%dO2fc!#61EdO4fbO2O4fUOIfF!#61~!#615!{0:U!{0<n!{0+6O2fmflfIfEfA!{0Ds!{0,q!{0Os!{0$_!#oK,!{4%!{07M!{0@nfl!}0$ifhfffpQ1\fefdfM!{0/MQ26!zn?!s3'b!s3/c!{0AofgfMO4fVfM!{0~!{0>!yb~!ybGV!yb<o!yb+7O2fnfmfJfFfB!ybDt!yb,rO1f>!ybKtO4S28O2!#k=,!yg'!ye7N!ye@o!{c$!yg%gfqQ1\fffefN!ye/NQ27!yXL!s3'd!yeApfhfNO4fWfNf>!ye~!ye:!#5g+ZfX!#WU%!#XK4!#5o$!w'%`!#5g%hO2fg!#5g3}ffO2O4fYOIfJ!#5S~!#5S+!zf:X!zf<q!zf+9O2fpfofLfHfD!zfDv!zf,tO1f@!zfKvO4!#mP%!zg1!zc7P!zc@qfo!|f$lfkfifsQ1\fhfgfP!zc/PQ29!zI?!s3'e!s3/f!zcArfjfPO4fYfPf@!zc~!zc4!yQ~!yQ>Y!yQ<r!yQ+:O2fqfpfMfIfE!yQDw!yQ,uO1fAf=!yQIw!yQ$c!yS4!yQ7Q!yQ@r!{O$!yS%jftQ1\fifhfQ!yQ/QQ2:!yDL!s3'g!yQAsfkfQO4fZfQfA!yQ~!yQ2!#5-+^f\!#Mc%[!#V{5QfP!v}&d!#5-%lO2fk!#CoElO4fjO2O4f]OIfN!#5B~!zf;[!zf<t!zf+;O2fsfrfOfKfG!zfDy!zf,wO1fCf?!zfIy!zf$e!#ih,!zj%!zf7S!zf@tfr!|f$ofnflfvQ1\fkfjfS!zf/SQ2;!zL?!s3'h!s3/i!zfAufmfSO4f\fSfC!zf~!zf+!y@~!y@5\!y@<u!y@+<O2ftfsfPfLfH!y@Dz!y@,xO1fDf@f<!y@Gz!y@$f!yB4!y@7T!y@@u!{>$!yB%mfwQ1\flfkfT!y@/TQ2<!y3L!s3'j!y@AvfnfTO4f]fTfD!y@~!y@&!#4x+bf`!#Ew%!#MV4!#5$$!#5>$h!#4x%pO2fo!#4x224fnO2O4faOIfR!#4dv!zA:^!zA<w!zA+=O2fvfufRfNfJ!zAD|!zA,zO1!#`q$!zAG|O4S2>!#ij%!zH1!zD7V!zD@wfu!|D$rfqfofyQ1\fnfmfV!zD/VQ2=!z&?!s3'k!s3/l!zDAxfpfVO4f_fVfF!zD~2!y2~!y2+_!y2<x!y2+?O2fwfvfSfOfK!y2D}!y2,{O1!#`,$f;!y2E}O4O2!#eW,!y1'!y/7W!y/@x!{0$!y1%pfzQ1\fofnfW!y//WQ2?!xzL!s3'm!y/AyfqfWO4f`fWfG!y/}!#4E+ffd!#E0%!#E~4!#4M$!#4c$l!#4E%tO2fs!#4E38frO2O4feOIfV!#4Em!z0:a!z0<z!z0+@O2fyfxfUfQfM!z0Cp+01@!z3,}O1!#_0$f=!z3D!sa'2!#]f'!z:,!z67Y!z6@zfx!|6$uftfrf|Q1\fqfpfY!z6/YQ2@!yt?!s3'n!s3/o!z6A{fsfYO4fbfYfI!z6w!x|~b!x|<{!x|+AO2fzfyfVfRfN!x|GA!x|,~O1!#^J$f>f:!x|FAO4S2BO2!#ci,!y%'!y#7Z!y#@{!{'$!y%%sf}Q1\frfqfZ!y#/ZQ2A!xrL!s3'p!y#A|ftfZO4fcfZfJ!y#u!#4/+jfh!#<o%g!#E/5]f!#6w$mfp!#4/%xO2fw!#OHExO4fvO2O4fiOIfZ!#4Cd!z<:d!z<<}!z<+CO2f|f{fXfTfP!z<GC!z<+!yg%1!#]{$f@f<!z?FCO4!#fA%!z@1!z<7\!z<@}f{!|E$xfwfup+01@Q1\ftfsf\!z?/\Q2C!y}?!s3'q!s3/r!z?A~fvf\O4fef\fL!z?o!xque!xq<~!xq+DO2f}f|fYfUfQ!xqGD!xq0BO1!#]C$!#:2%!xqCD!xq$o!xs4!xq7]!xq@~!zx$!xs%v!zL$Q1\fuftf]!xq/]Q2D!xdL!s3's!xq@!z-$fwf]O4fff]fM!xtm!#4,+nfl!#6\%!#=U4!#45$!#4K$t!#4,%|O2f{!#A63>fzO2O4fmOIf^!#3q[!yu:g!yu;!~z%!yx'EO2!vP%~f[fWfS!y{GF!y{0DO1!#\X$!#H>%!y{CF!y{$q!#bz,!vb%!y{7_!y{?!u?$f~!|/${fzfxp+01CQ1\!wa$_!y~/_Q2E!yd?!s3't!s3/u!y~DBfyf_O4fhf_fO!y~g!xllh!xl?B!xl+F!xl%A!xq%\fXfT!xoGG!xo0EO1!#\/$!#9a'!xoAG!xo$r!xq4!xo7`!xoCB!z|'!xt%y!zP$Q1\fxfwf`!xr/`Q2F!xeL!s3'v!xrDCfzf`O4fif`fP!xre!#3j+rfp!#6A%!#774!#3r$!#40$x!#3j$!x6$!~'&!#3p3Bf~O2O4fqOIfb!#3pR!yy:j!yy?D!yy+G!tb%C!|>%^fZfV!yyGI!yy0GO1!#[g$!#Gw'!yyAIO4S2H!#cc%!z$1!y|7b!y|CD!z%+A!z-,{p+01FQ1\!wk$b!z&/bQ2G!yh?!s3'w!s3/x!z&DEf|fbO4fkfbfR!z&_!xjck!xj?E!xj+I!xj%!v\$Cf_f[fW!xjGJ!xj0HO1!#[G$!#9X+!xj@JO4O2!#`0,!xi'!xg7c!xgCEp!zz+!xl0|p+01GQ1\!}Y$c!xj/cQ2I!x]L!s3'y!xjDFf}fcO4flfcfS!xj]!#3f+vft!{2,s!#765ifh!#4/%|!#3i+!#>n%D!#MbD!sT%4!v_$O2O4fuOIff!#4'I!z6:m!z6?G!z6+J!ts%F!tQ$faf]fY!z6GL!z60JO1!#[M$!#Gg+!z6@L!z6$w!#a9,!vo%!z67e!z6CGp!z;'!|K%p!z@+f~p+01IQ1\f}f|fe!z9/eQ2J!yw?!s3'z!s3/{!z9DHp!y>$eO4fnfefU!z<W!x_Zn!x_?H!x_+K!x_%!vT$Ffbf^fZ!x_GM!x_0KO1!#[0$!#9]+!x_@MO4S2LO2!#_c,!xd'6!xb6f!xbC!w,$F!xg;@p+01JQ1\!}f$f!xe/fQ2K!xXL!s3'|!xeDIp!z-$fO4fofffV!xeU!#3s+!#Hl%!uJ-!|86nfmf!#N~%~f}!tL$!#4#+!#9B%H!#@j3!vU$GO2O4fyOIfj!#3h@!y~:p!y~?J!y~+M!tS%!v8$Hfdf`f\!y~GO!y~0MO1!#Zr$!#GZ+!y~@OO4!#bf%!z#18!y{6h!y{CJp!z$'!|;%p!z,0!z$$LQ1\p!#;3+h!z%/hQ2M!yg?!s3'}!s3/~!z%DKp+01CfhO4fqfhfX!z%O!xWQq!xW?K!xW+N!xW%!vL$Ifefaf]!xWGP!xW0NO1!#ZX$!#9:+!xW@P!xW${!xY49f5!xW4i!xWC!vq$!zg%p!x\5!}:$M!xW&!#9O%i!xW/iQ2N!xJL!s3&p+01@!xZDLp+01DfiO4frfifY!xZM!#3U+!#B_%!uP-!vU6rfqfpp!#6H4E!#3[+!~-&L!#3[3!ts$KO2O4f}OIfn!#3[7!yy:s!yy?M!yy+O!tJ&!t8$fgfcf_!yyGR!yy0PO1!#ZV$!#GG+!yy@R!yy$}!#`+,!vN%;f7!yy4k!yyCMp!y~'!|6%p!wY0!y~$O!yy&!#Iy%k!yy/kQ2O!y_B!s6-A!s62B!z#DNp!y/$kO4ftfkf[!z#G!xOHt!xO?N!xO+P!xO%!vD$Lfhfdf`!xOGS!xO0QO1!#Z6$!#8}+!xO@S!xO$~!xQ4<f8f4!xO2l!xOC!v`$!z_%p!xT5Fp+01P!xO&!#9:$fl!xO/lQ2P!xBU!s6-C!xRDOp+01GflO4fuflf\!xRE!#3K'p!~s'Ap!u\5@!va6u!#MG$!#6M1I!#3T+Q!x_%P!#M2HQ!#M2$OO2!s/%BOIfr!#3n-!z<:v!z<?P!z<+!t[&!v?$Nfjfffb!z<GU!z<0SO1!#ZQ$!#G=+!z<@UO4S2R!#b3/!vf1>f:f6!zE2n!zECPp!zJ'!|Z%p!wq0!wV$R!zE&!#8[%n!zE/nQ2Q!y}E!s6-D!s62E!zEDQp+01IfnO4fwfnf^!zE?!xJ?w!xJ?Q!xJ+S!z#&p+01Ofkfgfc!xJGV!xJ0TO1!#Z1$!#93+!xJ@VO4!tE%!#^F2!xL'!#lk$3!xJ0o!xJC!vX$!zc%p!xO5Ip+01S!xJ&!}/%fo!xJ/oQ2S!x:U!s6-F!xJDRp+01JfoO4fxfof_!xJ=!#3a/!#;J+!wm%p!uY'!#U#2p!|55p!{L5M!#3m+U!wM%T!#@C3!tx$S!#3V&FOIfv!#3V$!z%7y!z%?S!z%+T!t;%!t%$Qfmfife!z%GX!z%0VO1!#Y|$!#G3+!z%@X!z%'!vJA!#zs$5!z/0q!z/C!#6z$p!w^5!#@\+U!z/&!#It%q!z//qQ2T!ygE!s6-G!s62H!z/DTp+01LfqO4fzfqfa!z/7!x?6z!x??T!x?+!yT&!#D<$fnfjff!x?GY!x?0WO1!#Y\$!#8h+!x?@YO4S2V!tH%!#]l7p!xG-!#lO%OOf2!xE+r!xEC!vS$!zd%p!xJ5!|[$V!xE&!|c%fr!xE/rQ2U!x5U!s6-I!xEDUp+01MfrO4f{frfb!xE5!#3F/!#5V+!uQ$!wv%p!#Tk>!vm9p!v+5Q!#3R+Y!wZ%X!#3R3Vp!xU$!#3R%JOIfz!#3R$!z0-|!z0?V!z0+W!t2%!uv$Tfpflfh!z0G[!z00YO1!#Yf$!#G2+!z0@[!#3I&!vHJ!#zY%OOf4!z3+t!z3C!vC$!we2!z=,!w2$X!z3&!#I|%t!z3/tQ2W!ykE!s6-J!s62K!z3DWp+01OftO4f}ftfd!z3/!x7,}!x7?W!x7+X!vp%!ul$Ufqfmfi!x7G\!x70ZO1!#YF$!#8\+!x7@\!x7'!{^M!#kt%OOf5Q1ef1Q1jfu!x:61!x:/!vH$!zb%p!x?5!|K$Y!x:&!#8}$fu!x:/uQ2X!x&U!s6-L!x:DXp+01PfuO4f~fufe!x8/!#3?,!ty$M!sW+!uN$!wy$!#O/;!vsF!v22U!#3H+]!wd%\!#LcH]!#3V$[!#3_&NOIf~!#3_$EQ!tH%@!zK?Y!zK&!#4e%p+01Wfsfofk!zHG^!zH0\O1!#Ym$!#G'+!zH@^!zH'!v]L!#zP&OOf7Q1ef3Q1jfw!zH/g00c5S2YQ1D!um?Z!}:+Z!tQ%!u7$Xftfpfl!upG_!up0]O1!#W6$!#6M+!up@_!up'!yTL!#iO&OOf8Q1ef4Q1jfx!up,!uf$!};$5!};/[!uR,p!zz0!}O$!yX%!};&!#Eh%y!};/y!vS0[!vS&!|u0M!},2N!s62O!s62P!}MD!t\$Tfy!#{1%fyfi!}N'S2[!}S2!u9$Q!s]+!uf$Zp!#Ec9!}gK!vJ2Y!}S,a!w}%`!}SIaO4S2!tf$_!}V'ROIS2]f1O3!&2E$i2B2mspB012B!x/&4!x//Zp!x&:!#B~+\!x/&!#;o$fx!x//xQ2Z!#5l4!x,S!wu@!w9$Sfx!#Yk%fxfh!#;Y1!zR%2[!x#&2]!}P?\!#4?/!x>%fvfrfn!}MGa!}M0_O1!#ZG$!#H$+!t@&2\!t-%!y,L!#za&OOf:Q1ef6Q1jfz!#4$-f0Q1mf7!x'/^p!zV5!}C,!x:$`!x'&!#CS%|!x'/|!v70^!}47P!wu2Q!s62R!s62S!x=D_p+01Wf|!#RR%f|fl!x;0n!sK+]p!uT:!zh$a!uO&!#@k%}!uO/}!uO0_!uO7!u?H!s6-T!uOD`p+01Xf}!uO%Gf}fm!#>'5!#@D+!sV$!u_$!x5$!#El;!#3jE!vC2]!#3V+e!zE%d!#3VHeO4S2!t\$c!#3V&VOI!|\?`!|\0!uD%fzfvfr!|\Ge!|\0cO1!#R=$!|^,!|\'^!t-%!v3L!#d&&OOf>Q1ef:Q1jf~!|\3!z%$ap!wM0!z32!tg%!z%&!#5}+@!z+-p!$%,$!v3-b!z/7T!yg2U!s62V!s62W!z/Dc!tt+A!#O[%!s2$fp!|\-!to'B!to0c!to7!t_H!s6-X!toDdp!vj'B!to%!wh$Bfq!{|4!w2,!sZ$!uP$bp!#:8>!|8F!|o2a!{|,i!ye%h!{|IiO4S2!sn$g!{|'Z!{|Ad!{|0!uD%f~fzfv!{|Gi!{|0gO1fr!{~1!{|'_!t-%!v3L!#[@&OOfBQ1ef>Q1jp+01C!|#3!yL'D!uL0e!yL7!y+8!s6-Y!s62Z!yLDgp!w}'!$?3%!u3$Eft!{;+!sP'hp!xT'F!#qQ%!s2$!%-m$!yt-!#9D+h!t/+fp!#<%>!z0F!zg2e!yt,m!w]%l!ytImO4S2!u;$k!yt'^!ytAh!yt0!uD,Cf~fz!ywGm!yw0kO1!#A6$!yy,!yw'`!#L&-p!v6E!#b;&OOfFQ1efB!yw&G!yw3!x0'!sD$!v^$H!#F=%p+01IfxO2f9!#7G%kp+01ip!x+5ep!wH'm!#7G%!sp$ap+01!%d7$!&R:$!sa+!sE$KQ1\!vs6!%`<+!#HQ%!ti$iO7!sm$5frame!tR1b!tW+K!sg$g00cSS2b!sY$g00e3S2c!u^&K!zx$g00fIS2dp,2R!vY$!u3$KO3!sB%g^S2e!sW'!tL$Q2a!|'$g00i2S2fQ15Q15g003OS2gQ16!yy$1Q11!x_&g00iSS2h!xd%Q11f0O3O1g00j0S2i!s=14S2jg00jMS2k!ta+dO2S2lO3i2C2pnpB012CQ1\!tr'kfS2mQ16p,7cl_liv!v3%O1Q!sj-cO2S2n!#ZT$2m!&YS$g00l?S2oO2S2pp,9cl_!vr$s!sf&g00l^S2q!sk1r!tF'n9S2sg00nSS2tQ16Q2nO2g00o3S2uQ!s9$!ta4O2!s?$5Q1\O2S2vO!#_%,3Q2pO1S2wQ2rQ!tD-dO2!#\\%!&WK%oJS2x!tc/Q!s5-!sT'g010bS2y!|{'!}3%2lQ2!{$$nQ1\O6g012CS2z!xb%1O2!s$7!#4f/dp!y}'mp+0!y/%!{t$!{I$!#:}1!#GT;!}o2!|X2j!#4f'2!#3W$21!#4fG22O4S2{p+020!#4f&c!#4f@m!#4f/!uD,Hp!#W+&@!#4lE22!#4l-20O1f{fw!#\A$!$6S-Q2{!t7%!v<L!#\D&OOfKQ1efG!#4l%L!#4l0!#3[+!sD$!wk$M!#3[8n!uh6!#3X3k!sq+!s5$!wf$Np+01oQ!#3S%Q!#3N'N!{$%!#3I,f!s=%!|z%!#3D&!se$l!tY0!%_^&!#<[$!#3Q&Q!#3L$2j!}u/gO2S2|O3!~[1Q!~V6k!~V1fO2S2}!sT+!~F5!sV$q!sV1~!sV&s!}|%Q2}O2Q!~29k!~2%!~#/2wQ2~!sz/gO2S30!}z-!}f/f!}u1!sR$1!tN&!}s3|Q2}!{u&\O6Q!}n%N!}n=!xB0!{C,!wf$!xL$O!zm$!xB5O!xB4!}O$O!xB2Op!#;/$!xB,!#yM$!xBIhO2S32!xBGlO1Q2|!x3>lO1Q!w$'!w|,|!w|<l!w|830!w|/h!#6u/Q3!w|0!sC+!wj332Q2|!~q$!wj/O!wj9!#6X/h!wa'21!vg$p+01op!}9'!#Ca1!#6lJ!#7K1n!#6X+6!#6X$5!#6XH6O4S33p+024!#6X&g!#6X?!$3k$!#3n&!uD-Lp!#6]'!#6XF6!#6X/4O1p+01@!#6]0!tL&33!#5&$!v?L!#k{&OOfOQ1efK!#6[%P!#6[2!|S,np!vs'!wu$!vx$Q!x]%!|S4R!|S4!t+$R!|S2R!}:%!vZ/3!|SMkO2S34!|SGo!#5o0jO2S35!|b>o!#5o0!sV$6!|q235!|q<o!|q96!sz/!u3$7!#5o9j!#5o0!sR$8!}':4Q35!{4&!}',R!}';!wj-S!wj4!|6$S!wj2!zI$1!wj04!wjMlO2S39!wjF20O1Q34!w[=!sG%7!wL34!wL;20!wL97!wL/l!#5?18!w=/l!#5?;9Q34!}X$!w:/S!w:7!#5=/!vn$j!ws$!ve$!{V$p!#Me>!#5QD!#60122!#5=+:!#4-$9!#5=H:O4S3:p+028!#5=&k!#5=@5!#5=/!uD,Pp!#5B'!#5=F:!#5=/8!#5=$!#EV$!#5B-!#5@&!uL%!vBM!#z?&OOfSQ1efO!#5@%T!#Rc1!{~+U!{~4!$-&$!{~2V!uk$!v/07!{~MoO2S3;!{~G3!#4j0nO2S3<!|5>3!#4j0!sV$=!|D3<!|D<3!|D9=!sz/!u3$>!#4j9n!#4j0!sR$?!|V:;Q3<!za&!|V,V!|V9!wX0op+01W!wX2W!zS$!wX08!wXL20O2S3@!wXG4O1Q3;!wI>!sG$>!w:3;!w:<4!w:9>!w:-20!#4X1?!w'-!sC,!w$4@Q3;!|s$!w$/W!w$5!#4V-!#3T$n!w_$!vc$p+027p!#B14!#Z2$p!#4jG!#5I126!#4V+>!#3G$=!#4VH>O4S3Ap+02<!#4V&o!#4V@9!#4V/!uD,!y`$!#4[$!#4VF>!#4V/<!#4V$!#S3,!#4[+!#4Y&A!#]Q-!vEF!$/t&OOfWQ1efS!#4Y%X!#4Y2!{o+2!tS$Y!{o2Z!u^$!uz0;!{oM3O2S3B!{oG7!#4I/22O2S3C!{~>7!#4I/!sV%D!|53C!|5<7!|59D!sz/!u3$E!#4I822!#4I/!sR%F!|G:BQ3Cp!zT%!|G,Z!|G7!w?-[p!#4{$!w?-<!w?M4O2S3G!w?G8O1Q3B!w0>!sG$E!vy3B!vy<8!vy9E!vy/4!#401F!vj/4!#40;GQ3Bp+02>!vg/[!vg3!#4-/4!ws$!wD$!va$p+02;p!#P+4!#KX+!#4BD!#4y12:!#4-+B!~w%A!#4-HBO4S3Hp+02@!#4-%23!#4-@=!#4-/!uD+!#^&$!#43$!#4-FB!#4-/@!#4-$!#Pa,p!#43-!#41&H!#41$!vHL!#`C&OOf[Q1efW!#41%\!#412!{Y']!uE$!uf0>!{YM7O2S3I!{YG;!#3r06O2S3J!{h>;!#3r0!sV$K!{w3J!{w<;!{w9K!sz/!u3$L!#3r96!#3r0!sR$M!|1:IQ3Jp!z@%!|1,^!|15!vkB8O2S3N!vkG<O1Q3I!v\>!sG$L!vM3I!vM<<!vM9L!vM/8!#3F1M!v>/8!#3F;NQ3Ip+02B!v;/_!v;1!#3D/!~B$6!vn$p+02@p+02!#Kv$p!#?h/!}D$!#3XI!#472>!#3D+!%NA$2E!#3DHFO4S3Op+02D!#3D&7!#3D@A!#3D/!uD+!$/%,!%OYF2!%UJ/2D!#3D$!#Nh,p!#3I1!#3G&!${l$!vKM!#]/&OOf_Q1ef[!#3G%`!#3G2!{0?:O2S3P!{0G?O1Q3P!{0>?!~f1!t$$Q!{?3P!{?<?!{?9Q!sz/;O2S3R!~f::!~f1!sR$S!{Q9!uw-!sM$TQ3Pp!yq%!{`,b!{`3!v58@O1Q3T!v5>!sG$R!u~3T!u~<@!u~9R!u~/<!~?2S!uo/<!~?;!ul-<O2Q3!s0$F!ui/c!ui/!~I0!}G$:!vB$p+02Dp+02Cp!#>'4!~l$!~]J!#3<2B!~I,!%Em$2I!~IIJO4S3Up+02H!~I';!~IAE!~I0!uD+!#Wt$!~N%!~IG!%N=/2H!~I%Tp!~N?!~L'!$hk$!vNM!#Z;&OOfcQ1ef_!~L&d!~L3!za5B!#=g0=!y6+!zm7C!}|1>O2S3V!z|2!ss-!sF$W!{3<C!{39V!t1/?O2S3X!~3:>!~31!sR$Y!{ED!sM$ZQ3Wp!y[%!{H,f!{H1!u{:DO1Q!ta'!}j,Z!u]<D!u]9X!u]/@!}j2Y!uN/@!}jF@O2Q3Zp+02J!uH/g!uH,!}h0!|f$>!uw$p+02Hp+02Gp!#<O4!~3$!}|K!~[2F!}h,!%>E$2M!}hINO4S3[p+02L!}h'?!}hAI!}h0!uD+!#U'$!}m%!}hGN!}h0L!}h%X!}mC!}k'[!tL%!vQL!#WM&OOfgQ1efc!}k&h!}k5!zC5F!}@1A!y9+!}=6BO2S3\!z^<G!z^8!t'-BO2!s5/CO2S3]!}I:B!}I1!sR$^!z|D!sM$_Q3\p!y<%!{#,j!{#/!|~/_!uF<H!|~9]!u:/D!|~2^!u'/D!|~FDO2Q3_p+02N!t}/k!t}'!||0!{z$B!uR$p+02Lp+02Kp!#;&4!}G$!}8K!}o2J!||,!%3?$2Q!||IRO4S3`p+02P!||'C!||AM!||0!uD+!#Qv$!}%%!||G!%B`/2P!||%\!}%F!}#'!$A~$!vTM!#TC&OOfkQ1efg!}#&l!}#3!|R6E!xC$!z/9J!|OCF!|O1GO2S3a!|O:F!|O1!sR$b!zMD!sM$c!s8/F!xs+!z\,n!z\,!{}+a!th/H!{}2b!tY/H!{}FHO2Q3cp+02R!tG/o!tG%!{{0!zy$F!tr$p+02Pp+02Op!#9=4!|F$!|7K!|n2N!{{,!%&T$2U!{{IVO4S3dp+02T!{{'G!{{AQ!{{0!uD+!#NR$!|$%!{{G!%9R/2T!{{%`!|$F!{{'d!tO%!vTO!#Pz&OOfoQ1efk!{~%20!$J~2!{>3I!{>1J!yT1!yQ-J!{;1KO2S3e!ycD!sM$f!s8/J!x3+!yr+22!yr'!zt+e!t:/L!ztFLO2Q3fp+02V!t$/!#w&$!zr/!yp$J!tQ$p+02!sc$!w}$!#731!{=$!{-K!{e2R!zr,!$u;$2Y!zrIZO4S3gp+02X!zr'K!zrAU!zr0!uD,0!zw,!zrGZ!zr0X!zr%d!zwF!zr'g!tO%!vTO!#MK,OOfsQ1efo!zu&4!zu5!zL1M!zL1N!y8FOO2S3h!s8/N!wb+!yG,6!u}%!sp@PO2Q3hp+02Z!sa/7O!%A,/!x~%N!t0$p+02Xp+02Wp!#584!zK$!z<K!zs2V!z$,!$g0$2]!z$I^O4S3ip+02\!z$'O!z$A!%$>/!uD-!sb$!z,%!z$G!%$G/2\!z$%h!z,F!z$'!$c%$!vTP!#Ic0OOfwQ1efs!z'&8!#>z2!xh=RO2!s5/!%Pg$2\!xt/:O1g013iS3j!$ZE$2\p+02Zp!xv5Vp!x:'^!$ZE$!xB%Rp+02;O<S3kfjO2g015CS3lQ3kO1Q3j!$bc'2<!wf0]!wf&!$b3-2!$~B12!$td12!$rK12R!$bc6S3mfgO2Q3lQ3mO1!+,8,!yq8cO4S3nQ!+,y03nQ!+,t03nQ!+,o,3nQ!+,j&!|R0!vA,_!vF$!u_$!vH1!#6z1!}#$!|pA[p!wW0\!|R,!#<h%c!|RIdO4S3op+02b!|R'U!|RA_!|R0!uD,:p!#J1&2!|RGd!|R0b!|R%np!#t8&fp!$7$&^p!$HQ&Vp+01!$s<&3o!#@q1!vTF!$SA$Jp!$}-&BOOf}Q1efy!|U&>!|U/p!#q:$!xJ%o!xz%2Y!vo$N!s+$!xR-!{w$!xW$ap+02`p!x\'!#5B1!x\P!vu$!|b$!x\$^!xR,fO2S3pp+02e!xU2f!xr'!x:%W!x:Aa!x:+S3qp!u/0<p!#K|&4!x=Gf!x=%S3r!x@&dO!#aT+!#ES,p!#5v5!t-%f0O2S3sp!vDR!#EX3OOp!#N\$ef{!xE&@!xE/i2D1zpB012DQ!+>F&!x:~!x:;!x,9Q1Nf0!x'8!wf?!w;$f0!w8SQ1NO2S3tp!w9~!w9$p!#4>$1!|M$@g016WS3u!tS%g0185S3vO2S3wg018SS3xQ18!+<I,:!+;o'3yg019;S3zQ3yQ1I!sB$g019^S3{!s9-O2O3S3|O2S3}O2Q1@!}}$@f0!tB+:QS3~g01:nS40Q3v!s`-1S41O2S42O3i2E1b!yB$ES4!~\%!#UM'~Q40!|X%Q3wO2S44g01;K!vv$!sr'S45O2!s/%6Q43g005@S47!x]$!sJ'!#9~&!s6%Q45O3S48dS49Q48g01<1S4:!sH/11!uD%!tW044!yN$1O2Q4!$[P&D!#4]%3v!sZ8f0!uk/O2S4;!sb/47Q1@Q42O2S4<Q!uT$<MS4=Q3vg01>2S4>!s1%?KS4?Q2sp,5lv_ofg01@2S4@O1!s8-AOS4A!ue%Gg01BlS4B!sE'Q4@!xL$4CQ!s;/A!s;%DO2S4Eg01CLS4FQ2o!y_$sQ4B!sq%D1S4G!sq0Q4C!u4$1Q4CO2!sw0Q4D!sA'DO2O<p,5Hlv_eO4S4HQ4EQ!u@'fk!st'!s3,!u6'!tt%!sH,O1S4I!s;0!u1&JO2S4KQ!u+4Q!u#$!sg,Q4I!td'I!u#$!sm,Q4J!sA'J!u#'fk!u#%LQ4Kg01DSS4M!vU4NQ1GQ3v!u^$S4OQ!sI$!tm1P!sI'!tv$QQ!sl/!uM&R!sI'CO2S4S!sl0!sI&T!sI'IO2S4Ug01E8S4V!+Gv&!+G;$4W!s6$>O1S4XO2S4Yg01E`S4Z!sa$WO2S4[!so'XO2Q!s?$g01F<S4\Q4W!s<$S4]O2S4^!+Lr%4_!s/'`!sa'!so$ag01FYS4bg01G5S4c!sf%!%A,$0000i2F2Ha!{N$FS4dQ4aQ4b!si']O2!+Lx'!sF$ef1Q47g01GYg01H?!t7'O2Q4[eO1S4fQ4_Q1[g01H`S4gO1Q13Q4gO1g01ILS4hQ11!s3%jS4i!s3'JHS4jg01JlS4k!s;'KWS4lg01L6S4mQ4mg01LVS4ng01M6S4oQ!sQ&Q4lQ!sG$Q!sB%ZS4pQ11g01NES4q!~U%O2S4rg01NhS4sQ4rO4g01OOS4tO7Q!sr9Q!sm$Q!s]$OoS4ug01PVS4v!s<$!s~$!w'%wQ1?O3S4xO4Q4tO7O7g01Q9!sz,nO2S4yg01Q[f0f2!va%RMS4zg01RmS4{!#5R$!s6$SMf0f!vp${O3dg01T9!u9%f1O3O4S4|i2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$IQ1!x?'3vO2Q4^O2f0i2J7__arith!sL$Ji2K7__sat13!s7$Ki2L!s7&2!s7$L!s='M5cstr!s;%Mi2N!s5$1!s5$Ni2O!s5$0!s5$Oi2P4cstr!s4$Pi2Q6!}h$!sD%Qi2R6Hlv!s6'RO2O2S4}O6Q45f0O6i2S1H!sA$S!#7Y%46Q42O3eQ3uQ3w!#7Z+g01TXS4~!s;0O6g01V6S50g01V^S51Q3wg01WJS52Q3yQ1?Q3|O3S53O3S54g01X5S55Q3wQ3y!sA$O6S56!tJ&54Q42Q1@eS57O3S58g01YUS59!#Ae+Zp!#Aj&cp+02bp!#Ao&!#P-+!#AoT!#M@1`!#Fy+hO2S5:p+02!'PI04z!{e%[4S5;Q3vQ1f!+P%$5<O2Q5<Q3vn010!s#$20000S5=O4S5>p+02YOI!#GJ;c!#GJ+5!s7$!uX,!sb$!#Lf$!#GJF!+<~%S5@Q3wp!#zM%!#LbB!sQ&!v\O!%06$!#LZ,!#B~$BQ1ef}!#B~%!+=K'Q3zQ1`!yW$R!+Wx39!+X;3RQ!+Ws+O1O1S5AO!+Wu25BQ3{Q1`Q5BO2O3S5Cg01[QS5DQ5!t>%^!t>$TO1S5E!sR$!s7$!sq$2O3!sI-RQ1;O1S5FO1!sN,1U!sN'|O4S5G!s:$!sM$HQ1cg01\=S5I!z}$!s+?g01\j!+S-$5!#te$@!vL%2Q5JO4!s8,^O2S5K!s;126O2!ss'!sc,2P!sc&S5L!sS/bO2S5M!tQ1!s\-T!s\+N!tD,nO2S5O!sT6L!sT&O4O4S5!+>U$@Q1eO2S5Q!uc7!uS-V!t8+!#f^$@!#F:$5S!t66N!sR+T!uB/>O2S5U!uB<R!s\+V!tE,fO2S5W!t^6!t2,XO4S5YO4O4Q1j!x#=!sb-Z!sb+Z!uB&5@!w[8O!sO+[!u?/a!sS,!sY4S!sY+\!t?,jO2S5]!tX6!uj,^!w[%_!t_'?O2S5`!u?95S!s[&!%ER$!#H:%5b!t]6M!t/+c!u8/:O2S5d!u;<Q!s\+e!tz,!zI$f!u;6J!sT+gO4S5h!yw%!#3?%F!#LE&9!s%7RQ!+c]&S5iO1S5jO1S5k!~q+2S5l!#4$4O7Q47Q1AQ1aO1S5m!tY$aQ5CO2S5n!#>[$5mg01]WS5oQ1l!{J$Q5nO3dS5pQ47!#>z$^YS5qO2S5r!#?5'_9S5sQ5CO1Q5q!sU$t!t:'4g01`9S5u!+l?$5vO1S5wQ1vQ5vQ1wQ!s?$Q5GQ5HO4O2S5x!tX&wg01`eS5y!s~&x!s~$zg01aVS5{Q1@!#3Z$c2S5|!%g#%!{,<!wx91GO!#4&2_O2S5}!s;127O2Q5e!s8/cO2S5~!xx<U!xJ'60!t%,oO2S61Q5c!zr$62Q!#3DCW!sm+3!z|$!|]0?O2S64!s\'!|E-gO2S65!su6!}N+66O4S67!tV%8!~^K[!se+9!s;%!#<rF!%MU%S6:O2Q5LO4Q!#7>+!#6{,kO2S6;!tC6!~w+6<!t}%=!tJ/!#>w/!%ON+S6>O2S6?!uA1!~U&f0O2S6@Q!#6d0;O2S6A!sQ'!#6I,cO2S6B!th6K!th+CO4S6D!tm%!&eI&Q5lf~!}8&!%O8-2i2T1tpB012T!#Ct$f0O5!#ZG'd:S6FQ3wQ3xQ3yQ!#Yn+SO1S6GQ!#Yl$6GO2O3S6HO2S6I!#Yg5!sH$S6J!#V[%ES6K!#YC/1HQ3vQ6IO2O2Q6K!#Vz%6J!#Xl%@Q6JQ6JO3!#B~,44!sV&g01eWS6L!sh+6Q50g01g;S6MQ3wQ!#Fv'6HO3S6NO3S6Og01ggS6P!#Fv%6HO3O6S6Q!t>'OQ6JQ1@eO3S6RQ!#Fn-[p!#k;&dp!#Fs/!#o{1!#FsO!#`f+^p+02!%W4+2iO2S6!#Dm$Q!#F'$ZOI!xm&!|:/6=Q!yw55b!ym%6AQ!y#%!x|?!#D8K!s;2!s>2!y0$TO1S6U!#8b%6V!#DQ36!+u]3S6X!#Dd%6X!yd%YQ5DQ6M!#D<,9Q5FO1S6ZO1S6[!#D?+!st$!#Dg+!sA0!$xN$3Q6HO4S6\Q5H!#7?+!v^B!|q0!zL%!|o%]!vw=!#;p2RQ!#;N/6^!}<7Q47Q!#;F'6YO2S6_!#;F&Q!#;A$5lO2Q6_O3dS6`Q!#;1&Q5sQ6Y!#;+'6a!sp$!#:l3!um$O4O2S6b!#:l&Q5y!sa%6b!sa$cQ!#:b&Q!#:][H!#:]3`O2S6d!#:]18O2Q5VO4S6!#?~+2dO2S6f!t%;2!#F7'6g!s;,0O2S6h!wP$O4S6i!#:`DX!sm+jQ5SQ!#Ht0@O2S6k!s\'!#8\,hO2S6l!su6!#Ie'6mO4S6nO4S6oO4S6p!#:cJ\!sh+q!y~&!#:cE!+]o%S6r!#>G&!#>:'!#=w-lO2S6s!tC6!#K6'6t!vX%u!tJ/!#:c/e!#:c,vO2S6w!uG96@!sx&x!|&$!#>X/<O2S6y!sR'!#>X,!xb$z!to6!#LQ&S6{O4S6|!|p,DQ6^p!#n'$!|T$!+_f-!&;~$T!#7c$!#:e/iFS6}g01jcS6~!#9N%!#:A2!#jf$3v!#:l$1S70O2S71!#:Q'72!#ln544!#lq%6JO2S73!#jh%74Q!sU&!#kD>!sU'Q!t4+!#kx&6G!sZ8Q3v!#lT&S75!s]/!#;w$7!ss$3Q4=Q6GQ4>!s+$!#iM$LQ4KQ4NQ4OQ4PQ4QQ4RQ4SQ4TQ4UQ4YQ4`Q4dQ4eQ!#cS&Q!#cN-Q!#cI%Q!#cD%Q4j!#as8!#b2@Q4s!#az%6GO2S76!#ar%!s^A76Q4uQ!#bG,Q4yQ4|!#a?$!#a3$!#a&26G!#gi$6GQ4]O2O2f!#_T$J!#`]$!#`i-!#``$!#`W$!#`N$!#`F$!#`<$!#`2+O6Q44Q4}O!#^Y&74!wG$eQ6}Q3w!xo$g01kHS77!s6'O6Q50Q51Q!z3%3S78g01leS79!s9&2O6S7:!sx'8Q71!#?[%7;!#?[/!$0N+ep!#?`/!$0]6!#?`J!#z}1b!}6$0p+02jO2S7<p+02i!#?[%[!#?[+!#52,6uQ!~o2!#;b%[O4Q6yQ!}p%S7=!}sB!#?a<R!s/49!sJ1!s%-6Z!#?5,7>!#?H37?!s95@!#?[%7@O2O3S7Ag01nDS7B!#]A/6TO1S7C!#?=+!sq$!#?X+3v!sA->!#?s86[O2O3O4S7D!#?k/!v\0eQ!#;J'!#;/&!~4$S7E!#;,&7FQ5QQ6o!#Xw$!vy,!#TR5RQ5jO1S7G!uh+2S7H!#6=9!#?k/7AO2S7I!#?k16^O2Q7IO3dS7J!#?k/7A!#?k'7K!#?k8!um$O4O2S7L!#?k-!sa$7L!sa$M!#?keI!#?k3aO2S7N!#?k19O2Q5\O4S7O!s;,eO2S7P!t%;2!#R^'7QQ6@!{L$O4S7R!#?^DY!s`+SQ5S!#Tk1!w2$T!xe'!#=W,iO2S7U!su6!#Zx'7VO4S7WO4S7X!#^xL]!se+!&8k$!#?[G!+o5%S7Z!#CE%!zi5p!%fF$S7[!tC6!#W&'7\!vU%]!tJ/!#?[/f!#?[+7^O2S7_!uA0!#3j%!#CB/=O2S7!#_O'!#CB,!xA$a!t^6!#_:'7bO4S7!#XT$7d!|]%EQ!|6%A!|6&E!#?M578Q71!#?M+Q6FQ71!#S/3R!s%C!$-\%S7e!s,%f!s6'g!s/'hO1S7i!#Sr%7i!#4W$jO2S7k!#@W61HQ70Q1f!$,Z&7lO2S7m!#@W+n!#T&270Q7kO2O2Q7n!#?1&m!#T&'7mQ7m!#T&/!#A%$!#?T$!s^%6L!sk+6Q50Q6MQ71!#T$+7jO3S7oO3S7pQ6P!vF$y!s<$O6S7q!t7'pQ7m!#;F&r!#;F/]p!#T$&fp!#;K/!$E&;!#;KE!#r#+`p!$3h$!#;F&kO2S7sp+02j!#;F%\!#;F'!s+/7OQ!#35'7QQ7E!~r+tQ5QQ!}J'!ylD!#T%B!#;F19!s>97h!#:v+uO1S7vO!#;63w!s95x!#;I&x!yp%y!#S~/!#;</w!#:y/!sA0v!sA&7jO4S7z!#;%;!vQ2!~a%7mO2S7{!v\+|!v\9!#Sc4!#:y0}!}i:!#:y0yO2S7~!#:y17HO2Q7~O3dS80!#:y0y!#:y'81!#:y9z!#:y&82!#:y/yO1Q82!sa$3!#:yTgQ5f!#:T$5dQ5NO4S8!#5H,fO2S85!sX1!#:J,!#RH'86Q6@Q5L!vx$87!#:J3ZQ5S!#7v$!sb+BO2S88!sG&6gQ5]Q5^O4S89O4S8:!#9_C!#v'%S8;!#9ULl!#9U%8<!#=/%!y=05OQ5R!u8%!#eG<g!#9,+8>O2S8!#Zn0!#9,%eO4Q!#tn'60Q5WQ5XO4S8@!t-%!&;5%FQ!ye%!&,|%2F!#8P6pQ7m!#Pw/o0S8BQ7m!#8U99Q!#7|'8CO1S8D!#7|%8D!}2$8EO2S8F!#7|5g020MS8Gg020kS8HQ7lQ!#qF;!s%~!s%a>!uq%I!#432!s$~!s$&S8JO2!#6_0R!s%~!s%Y!#7g+!s$}S8K!s1,LO2S8MO2S8!%C/&E!#W$%!yx%4]O2!#W028Gf0Q8L!|u%OQ!s`+!#W'&8NO2!#>`&mO2S8Pg021KS8QQ7lO1!#SF'!st'Q8P!su&!sr$eQ50g022nS8RQ7m!#?&+8EO3S8SO3S8Tg023ZS8U!|x$y!sA$O6S8V!t%&8TQ8N!#?/%8W!#?//^p!#ST&gp!#?4/!$X_1!#?4O!$4g1d!#?/+lO2S8!sr$k!#?/%]!#?/784Q!#7r'86Q7{!#7W'YQ5QQ!#6r&!#4KC!#?/Q!z@2!s>'8C!yF/Z!yY5[!s95\!#?+%8\!#4x$]Q5DQ8R!#>i5!sd$!#?+8!t:$2O3Q8EO4S8^!#?+;!vN2!#8`$8NO2S8_!vY+`!vY9!#S/5!#S2$iO1S8aO1S8b!uP+2S8c!#8U9!#?</8]O2S8d!#?<2}O2Q8dO3dS8e!#?</8]!#?<+f!#?<8!uu$!#?<$g!#?<-!sa$8g!sa$h!#?<S6CQ6B!#?<$6AQ60O4S8i!#>9+gO2S8!#=s1!#?<,!#Q~'8kQ6@Q5e!w0%l!#?<269Q5S!#=]$!sb+CO2S8m!sG&7QQ6;Q6<O4S8nO4S8oO4S8!#jUB!$%@%S8!#jKM!&Ef%O2Q5NO!yM161Q63!u8%r!#?<;!&G7+O2S8s!u]1!#?9$VO4Q!$%1'6gQ65Q66O4S8!#j}$8u!z9%GQ!yb%C!yb&G!#?958TQ8N!#Pc04!#M|$Q!#OO641!#OO,8vO2S8w!#OO'8x!#OO241!#No&8x!#7U&w!#OO'8wQ8w!#OO542!#OO/!sk'!#OO&42Q7oO3S8yQ6PQ42!#OA,8z!t%'yQ8w!#78&{!#78/_p!#OF&hp!#7=/!$^++!#7=T!#}11!&MV+2mO2S8|p+02l!#78%^!#788iQ!{n+8kQ8_!{S+}Q5QQ!zn%~Q1jQ!xMDQ!$AYP!s%-7uO1S90!#6l391!s952!#7#%92O2O3S93!#O,/!$A^-!sd$!#7#+!sA00!#O,-94!#7#/!ue%!s2&rQ!{r5!#7,%wO2S95!{}+!{l%!vB'!#O&4!#6l/96!|0:!#6l/93O2S97!#6l18cO2Q97O3dS98!#6l/93!#6l'99!#6l8!ub$O4O2S9:!#6l-!sa$9:!sa$;!#6lT{Q6z!#6l%yQ6gO4S9<!#5i+hO2S9=!s^1!#6l,!$@0'9>!z?$V!z?$9?!#6l3qQ5S!#55$!sb+DO2S9!{3+6Q6sQ6tO4S9AO4S9BO4S9C!#6lA!#}O%S9D!#6lL!,B9%S9EO2Q60O4!|T06hQ6j!u;%F!#6o;i!#6o-9G!u`1]Q6@!#9N$!#}@'7QQ6lQ6mO4S9H!t'%I!z+%HQ!ye%D!ye&H!#6o6yQ8w!#O&-259S9JQ8w!#FH%!#6t58vQ8M!tm%K!#6l'9L!#6l28v!#6?%8NO2S9!sX&NQ!sP+9KQ9L!#7-%9K!#7-'9KQ9KO3eQ9Ng026TS9OQ8MQ8vO2O6!#7C2!||%PQ!t,%Q6LQ8v!s3%!$4v$28:S9Q!uE&3S9Rg028fS9S!uX'!#H_'9RQ9K!#7J$!#7G/`p!#G^&ip!#7L/!$nR1!#7LO!#tu1f!#7G+nO2S9!sT$m!#7G%_!#7G'!zq/9FQ!y3595!y3+!xz%!xwB!#t#B!#7A4!#Gh3!$4U&O1S9U!#7=4!$4j49W!#7P&W!#7P$XQ7BQ9Q!#756V!#7P<U!#Gl87C!#sm%9Y!#7c/!vYD!}E%!zE$!va9!#G^5RQ8a!uR-2S9Z!|~:!#7e0XO2S9[!#7e196O2Q9[O3dS9\!#7e0X!#7e+]!#7e9Y!#7e'^!#7e/XO1Q9^!sa$_!#7eS7bQ7a!#7e$7`Q7QO4S9`!#6b+iO2S9a!s^1!#7e,!$E7'9bQ8_!vt$O4S9c!#7e27YQ5S!#6'$!sb+EO2S9!$NY&8kQ7[Q7\O4S9eO4S9f!#_iC!#uF%S9g!#7bLo!#GP'6gO4Q!#:7'9>!tf,!xS$hQ7S!uB%i!#7l;j!#7l/!tz1!#7l%NO4Q!#uN'86Q7UQ7VO4S9k!t'%l!z8%IQ!yl%E!yl&I!#7l59RQ9Kf0O5g02:CS9mQ!#3I0kp!#lY/!$aP+!#4m+!#531!#4|Y_p!#5%&Hp!#5-$!%^;$p!%=Q&<Q9EQ3wQ9KQ8Np!$|^?Q6Jp!%OmB!$'U%f<f;g02;kS9n!#9<'g02<FS9oQ5=O1S9p!%El%bQ1Gg02=_Q!$p$$1IQ7fO1S9qO2S9rO1S9sQ5=!$/h$5=Q9r!x2%tQ1bg02><S9uQ1!->f$!y]4!yw%p,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'6rd_eofp!x4$1y!v{+HOCS9v!u=$!%@c$!+?X+2oO2S9!~z$10f0O2S9xO3S9y!sN$1g02?_S9z!u'3f1O4g02A6S9{O3S9|!s}'yQ1yO!'4Y%S9}!'4b&U1gpB112US9~!%:P%HO1O2S:0O2S:1O!$8805=O2S:!#?0+!zh%!#_U&!#><$:2O2Q9pg02BNS:3!wx$O6Q9nQ9tQ:1!$7+HVQ4WQ!x4$:4Q!$ue'9q!$ue&!x8$S:5!uG&:6!s/'7!$tp%!$u@$9q!$u@+!ts$FS:8!$u:/9r!$u:1:9Q4fQ:6!$8Fvg02CdQ11Q!$sJ%wQ18!zo$O3S::O2S:;Q!$tL%!$8[E4rQ4uQ::!$8[J9s!$r_$:5!$8SbS:<Q9te!xB$vQ:0Q9n!vp$bg02DG!zR3Q1yO4S:=g02EgS:>!||:!|3&!|-'O7S:?O2g02GGS:@Q9nQ:=Q:?!|9-yQ!{z$:AQ4:!{K'x!-6x$p-0f0g02GcS:BQ4bi2V1on10112V0002!$od%i2W1e!y/$WQ:@!|{&1O2f0O6S:CQ:Bg02H@S:D!},%Q!}$62O4Q!|{$:E!w/$!-HF'2H_S:F!sV43O4S:Gg02J5!%Sb-!s9$KJS:H!s<-g02L_!sh9IQ3vO3S:Jg02N8S:!tE,NQS:L!s[9M!s[&NO1S:!+S^%!u'/Q:I!#Y{'3Q1KQ:J!s?-!$vW%3!s\+!t?&Oh!t6,g02Q>S:P!tN7O3!tM$!vD2RUS:Q!t}9R!sV&!tP%R!tP/Q1bQ!uj-SkS:Sg02UBS:T!tJ81!sr$O!#lo$1Q1Hg02VVQ!sT64O4S:UO1Q:SQ:UO1!zC$WmQ4WQ!vv64O4O2!#6X&!uQ&:N!u&'Mg02XJ!uT9V!u>'1b!#5'%:V!#56$:V!#:n+19Q!$/u$!wt-GQ3vg02Ya!t#9W!xC21!x|:X!%Hc1:X!%Hc1:X!%Hc-:XQ1QO3S:Y!tY,!u`$g02[6!t',O2S:Zg02\MS:[!~e-!y'64O4O3g02]a!se/!vl/:OQ1]!s>$!sk%1EQ:ZQ!s~C5!s~&_8!s;-0O3O3i2X1i!~P$X!#8G&!#4f$`O!vC7Q1!&8%$!%8y$!wA&f0!wm$!%8C$8I!wa%i2Y1!-Gf$Yg02ak!st%g02cB!zN82!{o4dX!wm9\!}I/!wP%\!{3%!wI%Y!}B+Q!|W64O4!|F,!sM'F!sM8:HO3!v3,!td&eo!v68!tN%!s$?!sn%f0O!%+X$Si2Z2E'!v@$Zi2[2g!s2%[Q:=eS:]Q10Q:AQ:CQ:BQ:DQ:E!#An/cQ:W!sz5!st%!sn'?eO4O4Q9nQ!#@[-Q10Q9yQ9|Q47!#8t$O2i2\3_H!#>Q$\S:^i2]2_H!s5$]!st%f=O!~f$_!sy$!w#&!#Wv$oQ2i!%&K%5>O3S:`!vy%!#Ef%Q9sQ:`!~#&`!#EI%Q1bQ!#EA~!#EA82h!tv0a!#EO-!t{$!v8'1EQ1xQ:a!#DS,!#AK,U!#DH-!s$%eg02gGS:b!#Kc1!t+%Q9KO6ef{p+02MOhOBi2^3sfE!w{$^OB!s-Q!%Jp/Yp!#L0&!$:Q1!%0+YKp!#MZ4_!#HT+gO2S:!#Zu&!%012Q5;Q1NQ!+#e$QQ1N!%/|0O4p+02X!%PE@!'FA&O2S:dp!uH0=p!%uH&5!#RQF!-MI%S:e!%/N%1p!&>D&ip!&Wz&ap!&sy&Yp+01UQ!%Ky$!vLO!'=+$Mp!'M&&E!%/y$AQ1ef|!#R6%!-Mq/e!x/~!x/;!wz71zQ1Ng02hl!#7v$f0O3S:f!%P1&!wo0!wR?:eQ1YQ:fO1S:gp!w/~!w/Ti2_1vpB012_!'qE$1!#fF0!#v]':h!s<$t!%9q~!%9q6!%9d6!td'4S:ip!%97$S:!+iy,!%8x>5@!%ZC$!%8L~!%8LJO7!$3>/@Q3uQ:hQ!%S<7!%RQ&!$M',!$4:,:k!#=H'2O1S:lO2S:!$K{+:n!$eT5!#j`$:hO2S:oQ!%S2':pQ:nQ49Q48Q!%RYE:o!%RY'!t?+D!$5]+!wq&!$5b14;!sS/!#U[%mO2Q:oQ8Q!xN+1!%Bv'!#=R$!sd&:p!sd$e!vM&!uo+Q4~!s60!$aw':hQ53O3S:qQ55!w$$!%BJ':r!s{'qQ:!$MU&:s!#lq%:j!yhHQ:h!yi~!yiPQ5C!%0M$!#f]3P!$F:3!%9{&!xq%t!$w:$5UQ!%8W3_Q!%6D2!%63&:mO2S:uQ5c!$H6%!%4g/!%3~95pQ5tQ5z!#h_A!%/z463Q:t!$dM%4Q!%-q%:vQ1jQ!%'1D!z'$T!xV%f0O5Q6QQ!%$'~!%$';!%#v&!#4j$!%#v+!u?%!u`&!%#v6:u!%#vN6YQ!$}G1!t/A6]!t/=!$|g96`Q6aQ!${CC!$yQ46j!x7$L!#pw$6nO4S:wO4S:xQ!$j<>x!tp$!$j</!tp%!$u-P7:Q!$m7~!$m7;!$m&&!xg%[OIS:!$w~&!uoB]!uo5S:z!urBQ7AQ!$jL7!$iz$:w!~B%!sn,!$iS<7JQ7KQ!$h/C!$fJ47S!xW$e!#oR$7WO4S:{!#3b-7]Q!$b~4:u!y2%7`Q!$b8%:!'nR%!$b8P7qQ!$^H~!$^H;!$^;&!xW%\OIS:}!v51t!wH$!v$&!uSDQ7yQ!$[[7!$[1$!sn6!$Zj;80Q81Q!$YFC!$X87:t!$4D$88Q89O4S:~!x8/8=Q8!#3X7!$V1%!$Ux%;!#LS$!$UxQ8VQ!$KQ~!$KQ;!$KD&!x8%]OIS;1!vG1Y!wH$!v$&!uSDQ8]Q!$Hg7!$H=$!sn5!$Gf<8eQ8fQ!$FBC!$E47:t!$$t$8mQ8nO4S;2O4S;3Q!$:?@:u!$:41S;!$:7'!$BzW:m!$Bz<:l!#KC,;5O2S;6!#FN';7!$342:l!$BB&;!%LG$@Q;6O!$2r&;6Q;6!$Bz5:m!$Bz/!sk'!$Bz&:m!$Bz$;8Q6PQ:m!$Bz,;9!t%'8Q;6!#Df%;:!$Bz~!$Bz9!$Bm&!za%^OIS;;!xp1}Q5QQ!xQ%<!yt$!w|CQ93Q!$@L1!s`%!y3>!#D>$;6O2S;=!$@L9!$@,<98Q99Q!$>aC!$=S7:t!$&'$9@Q9AO4S;>O4S;?Q1jQ!$:iN!x7$!z^-9JQ;6!$:d<;5!$:d&;@!zV,A!zV3;5!$9R%S;BQ!sE+;@Q;A!ze'@!ze,!s4$3eQ;BQ!$:T$;5!$:T6!w+%C!$:T,!t5'!zx$9Q!u0&3S;DQ9S!u>'!$:J';DQ;@!$:J~!$:J?!#a5&!zo%_OIS;E!y|'?Q!$6e@;=!$:@Q9XQ!$7q1!t2D!{0&@!$7q;!$7M<9\Q9]Q!$6%C!$4s7:t!$4s$9dQ9eO4S;F!#8Z$!$2#N!xG$!{&$!$1z,!w-%!$1z~!$1zU:hQ;@!$1zrQ!$1u';@Q9o!#VF+S;G!#k51!#9R'Q4Z!#WK'!$1b%;HQ!$-E,!#^7%!s}&!$-:4hO2S;IQ;GQ:3!t@/J!$-@$!ss$!$-@G:4Q:7Q:8Q!$+~~Q!$+^%qQ1!$XK-;K!$+nG;K!$+nJ;H!$+^`Q;HeS;LQ!#p\2!xG%!#p\':iO3S;MO1S;N!xP2;M!xK%;M!xF+O!#pb~!#pbE!t|%Pp!#pb@;P!$67-;Q!#peAQ!#p`,!#6Q%!sI$Q;@!#p`0!#p10!#pYK;GQ!{2$!#kX~!#kXKg02iKO4S;!s{$!#kFN;Gp!#oG~!#oG~!#oG~!#oG%jc!#oG,;S!#oGY;SO1S;!ty$!w/~!w/Q!#oB+i2`1sn200112`01021112D!s'$!&Mu9eO4S;U!&+F$a1E!sq$a!#p5$!&PS'o!&Pd2o!&Pd/o!&Pd,!sI';U!sZ2;U!sZ/;U!sZ&!&FV~!&FVQ!v=8fO4S;!ta$d!&FsX!sa%!&FvR;!&kL%!u`O!&FsS!&a%';V!ws%!#o8$1O!s+$!#u\~!#u\L!&P=%!#z,'Y!wC/!#npA!wC%f!wC%!#nwHsp!#ub~!#ub'!&O>9!w-~!w-DQ1O!&O>+!w+Q!&O>&!w%H!#OM%OO2S;!uM$!w4~!&O>$eQ11Q56Q58!#j-~!#j-A!$/L8f!&2t$;XQ!&8R;;YO4S;!tv$[!&8R'6vp!u%0!#K:$p+028Q6r!#v~%!x8$!#3zA!#3u&XO2S;[p!ueR!#Kv3!wU%D!#L}$!#kt5!#w_4!%[2@!s+&!$^p%Q;!$^n';\!%[K4!#PQ$DQ5lp!#lQ9!#w;I!#Qe%!%Du09h!%Dj&;]Q!%Dj%S;^!#lT>;\!%AN&!#lT,;_!#i7&!tv%!#lT>!%{t1Q6FQ;[Q!%{F8!#~P'S;`!#ZJ+a!#ZJ3X!%{K&;a!#Z;&`!#Z;+`Q;`!#az5!w?$!%|'&L!sk+!#az&;[Q6NO3S;bQ6PQ;[!%{6,;c!t%'bQ;`!#az&d!#no~!#noA!|Z%!%N++!x2D!%U`&!x2+!x/B!#z45!t2A!{L3`!{L+e!tK=!#ug$!#oe6!#zPI!s+%!%5=6p!'hz%;f!%5?&;gQ!%5?%S;h!#ou?x!%G$-!#ou$!#lU&!u$%!#or>!y:$!{V/}Q6~!v-%!&]r7!%p&';`O2S;i!$1T%;j!sU'!%p&>!sU'!&\|4!$2&375!&\e/<Q;iQ4=!sN+4>!s1,!%or~!%or[!~z-k!#XRHk!%owS!$3h,Z!v,,!%p%z;j!&Q$%!%p%$!y9$!%o|$;`!%o|0;`O3S;lQ!%ow$!sD%S;m!sn'lQ57O3S;n!#vw~!#vwA!#4@$!%C=+!|qA!~s&!#yh1o!|tB!$%_;!~e8!#3|%O4S;pQ!%@q,!t5,!#}\$!#wZ6!$%~C!%<r-!#pu4!uU&!#w&1q!#pm&!tF%!#w&>;l!#;{&8zQ!%8X~!%8X;!#t\&!xF%!%8KG!x@&O4S;rQ!%8K%!w7$!uoC!$%m;!t5895!t5+s!t5:}!v~:!$&4J!s+%9<!$xk/6@!%3a&;tQ5QQ9B!$&4-!#n`4!xs&!#nX/S;!%;L%H!ts&!%1&MQ8BQ8wQ!%XF7Q8GQ8!%1$$JO2S;vQ8LO2S;wO2S;x!$ES/1!sO&4]O2S;y!#8o+8OQ!sQ+!$C2&;xO2Q9PQ8QQ8vO1S;z!%QO49!%QO';x!%QO$Q8R!tx$SO3S;{Q8UQ8w!%Q7,;|!#4g&{Q;x!#B,&}!#u8~!#u8A!{K%_!{K8!xt2!%=H%O4S;~!xt/!xGD!$,$;!t58!#A|%xO2S<0!t@'<1!t@9!#~\$!#u>6!$,RI!tE&`Q!%'m'9b!%98&O4S<2!tF$fO4S<!$,R,9iQ!%%$1!{Y&!%%$%!%$o%<!#As%I!tv&!#un?{Q;x!#5N9ap!#5S&!se$!y-,!#uy6!y-K!#H{1gQ9wp+02n!y%&`!y%9!vG1<0!vG+5!vG,6Q1jQ!urD!$'H5!s`%!w%>95!w%2!t2'!#|J$!v~6!$'=J!s+6XQ5W!%j|%UQ86O4S<7!#H0+jO2S<8!sX1!%29,!&<e'<9!vD$N!vD%:!#|D28;Q5S!%0]$!sb+FO2S<!$/G&9>!%iR&S<<O4S<=O4S<>!vG,!s+6J!%m-'1!%29I30!$^f%<?O2Q7QO4!xV0;fQ5Z!u8%@!sz/!$`C/!/W8&O2O2S<A!ta0;eQ6@!%Cu%!vS'8k!%mN'<B!t'%C!x>%J!x>&F!x>&J!#8qE!%Bp$;xO!%Bp;;w!th%D!#Sf'<E!#Sf2!%Bp'!#4-$F!sX%GQ!sP+<DQ<!#|F&<D!#T$'<DQ<DO3eQ<GQ9OQ;w!%Bk39PQ!su%!%B`%!s3$!$/2&!u0%3S<HQ!%BV$;x!$/2,<HQ<D!$/25bp!#8}&kp!~z0!#aj1!~zP!#GX1h!$ft'30O2S<Ip+02o!#3&%a!#3&'!zO/<@Q!xl595!xl+!x[%!xXB!$/<5!t2D!zW%!w\$!t::Z!yl:!$/<J!s+566Q65!%N~%4Q8kO4S<!~e-kO2S<K!s^1!sE-!&06'<LQ<0!u+$O4S<M!#3+3qQ5S!}M%!sb+GO2S<N!sG&9b!%]B&S<OO4S<PO!%>?B!%`s&!#3%K1!%><'86O4Q!#5S'<9!tc,3O2S<QQ69!u?%R!#33;l!#33/S!tk0!#33%g!$CD$!uW&>!%aE'<!&:E$<U!xE%K!xE&!+p>%2K!#335!|P$!$3;&!{&1mp!#Iu/!#f{+!|N,!|l2!|]Zap!|b'Jp!|g%!s3$Fp!'Q+&>Q<?Q3wQ<DQ;xp!#kW?Q;`p!'EK0p!'Dk3!#Qq%f>f=!$3;+<DQ9oQ;YO1S<V!$,d2Y!$,d%Y!$,d&<W!$,d~!$,d:o!%4[%!vO$JOCS<X!$,Y%1!%=c/31O2S<Y!%4]$<ZQ!%<n&!%<i%<[!$,`%J!#:w$\O2S<]!%<i1;YO2S<^Q!#9%&!y=%!$5U0<^O2Q<VQ:3!vW$!$5J$<WQ<]Q:<Q<We!s6$XQ<\!%7X'Q:=Q!%79IaO7S<_O2Q!%74'<_Q!$~7Ce!$~7D<_!$~7'!v%/Q10Q<ZQ:^!sM$!$}n&?!|a%`O!$48/!yD%!$48';ZO3S<a!$}n3<a!yO%<a!$}n~!$}nAo!$42+!tv%b!yZ/!yW&<Z!$42+<b!$}n@J!$4/1!#;A1!sI$Q<DO6ef}p+02O!$4/]!#y<-!$ex~!$ex4!#u/8O!$}UA!,?#/6>p!tv0?p!'jS&7Q6:!#t|%3p!+0S&kp!+HL&cp!+c<&[p+01WQ!#yH$!uOO!,7e$Op!,3z&G!#tq$CQ1e!$jA7!$4D1!w2~!w2B1zQ1OQ!$|V+!vpO!$|N$!vp~!vpQpB!$|I4!$|9-:!,~9,!#{@@!$+[$!v-$!#{?B!#{4~!#{4$!$zX,:rQ!$v-+y!#}[H!$v-$!uB~!uBO!#}P5!$kU@;\!$nF<!#}7c!#|p$:{O4S<cQ1jQ!#|CN!$u3+;cQ!#z$'!$hK'!sw%!s2%!#x]7!$k?3!tIB!#x]5!t2Be!t2=!#xDc!#wp$:~O4S<dQ!#wp@!$hg3!tT%!#wpP;mQ!#pk'!$g>'!tIA!uw&!#oH0<e!tLB!#oH;!#o%$!$g]&!sn,!#o%]!$g,@!u6&!#o%0<f!tF%!#o%\!$c91!#m?$;2!uM&!t,C!#m?;!#lx$!sn6!#lxb!#lY$;>!#lYC:u!#lY2<g!tT%!#lYP;|Q!#j%'!$^m'!t4&~!tZ/!t,D!#h?;!#gm$!sn5!#gmc!#gN$;FO4S<!#xM,!#cK7:u!#gN3i!tW%!#gNP;9Q!$kT1!#gN~!#gN4!$T8$`OIS<!uZ1!#g2$!v'%k!w/$!uVC!#g26k!veB;=!#g2z!#e|7:t!#W8$<;Q!#e^$lO4S<m!uU$!#c=M!$kI8!#c=;;5!#c='n!#c=+o!$7}35!#b;%S<pQ!sE+<nQ<o!#Q{&n!#c2+nQ<nO3eQ<p!#c2%!$kI2;C!#c2,!t&'!$k>,!#c2$q!$k>%!#c20qQ<n!#c2~!#c2?!#Nb&!zY%aOIS<r!xC'mQ!#at@;=!#c$d!t2C!#c$%n!#c$|!#ar7:t!#ar$<NQ!#aT$s!#5W%!#_%NqQ<n!#_%2!w-%!#_%~!#_%U:hQ<n!#_%}nQ!$k1&;HQ!#\@,!$jd-!vI$!#J]&!$jY$!$jL,<]Q;LQ!#Yd3nQ!$f`&!$fE~!$fE<oQ!$f7$!#Y'4!$ex7!#Xo:!}3&!sI$Q<n!#Xog!$ex6!#Tk~!#Tk4!$ee$!#TUN!$ee$!#XG~!#XG~!#XG~OQ!$eV+!vpP!tX$!#XG~!#XGY!$eIOgO4S<t!%Nq$!$eD4;V!$dW/V!$dW'!sG'<t!sG/<t!sG$!$\6~!$\6Q!uj8hO4S<!tk$!$`Y~!$`Y,!#@Z$<u!+HA2!u`E!$\SS!$dv'<u!w`%!$Je%PQ!$`n1!$\a~!$\a@!$dv&h!wC'[!}+0!#]`@!wC%h!wC%!sd$!#]gB!$dv$!#`'~!#`''DS<v!$d|8!w4~!w4DQ1P!$d|+!w2Q!$d|&!w/H!#I$%PO2S<wp!w:~!w:+!~Q%!$e#6!~z$!$MK~!$MK/!$e#;!'-o&S<x!$e+<<yO4S<zp!$N6%!wa%8>p!u-0!#E$$p+02:Q8<!#o-%!+D-$p!#40?!#4'&xO2S<{p!ujR!#Ed3!w]%F!w]&!#^w4!#fZ4!$PP@!s+&!$\^&<{!$,['|!$Z\<!#dL$!#_T6!$e+O!$KW1<Q!$KW&<!&^3+<!&[L?<|!$Jm&!#`+,=!%J'%G!tv&!#`+>!$e+5<{!$e+94WO2S=!'My+=2!#T$2<x!$dG&=2!#Sq%=!+;:&@Q=1Q=1!$e#5!w:$!$e#+!sk'!$e#&<{!$e#$=3Q6PQ<{!$e#,=4!t%'3Q=!'HZ&=5!$RE~!$REA!|U%!$RE+!x,D!$U63!x&B!#kH6!t2@!{G2!wV$!{G$=6!tK=!#he$!#d^6!$e#O!$KS6p+!,Ks$=7!$KU&=8Q!$KU%S=9!#e5>!$e#%!%BB7!u$%!#e2=S=:!y=%!$e&3!za%!%pM8!+8K&1S=;O2S=<!{d,=!{d0!$e[1=1O2S=>!$e[%=?Q!sU&!$e[>!sU'Q!t4+!$e[&4WQ!$eV-!sF-!|s&<O2Q=>Q4=Q4WQ4>!s+$!$eT~!$eTVw!&D`Hw!$eDM4aQ4Z!uc$!$e2z=?!w4$!$e2&!yA$!$e2$=1!$e20=1O3S=@!$e2%!sD%S=A!sn'@Q=<!#4O&B!$WI~!$WIA!#4O$!$WI+!}$A!#3&%!#o70=C!}'B!$e6A!$WI7=<O2S=D!~r+EQ!$WI,!t@,!#ro$!#nZ6!#u>C!$Vq@!u`&!#nI0=!-Dz%I!tF&!#nI>!xP$!#<80=<!%]E<=;!%Gt,=GO2S=H!#3b+I!#<H2=;!%\e&=I!~S'H!#<H+HQ=H!#<H5!~v$!%]E+!sk'!#<H&=<!%]E$=JQ6PQ=<!%]E,=K!t%'JQ=H!zw'L!#po~!#poA!zw%!$Y?G=D!$Y?&=MQ!$Y?%!y]$!x=C!$ggA!t52!zw&HO2S=N!t@+O!t@:}!yW:!$grP<7!$JI/!&`f%O4S=PQ5QQ<=O4S=Q!#k?>!{O%!#k70S=R!#k:&!tv%!#qk>!y$$!$gu0=H!$gu?=GQ8JO2!$gr$=SO2S=T!$gr4=G!&'{18OQ!sN+!#;0'TO!':M&!w?%UQ8QQ=G!':H6=U!$gw&=T!$gw+=H!$gw$=VQ8UQ=H!$gw,=W!{['VQ=T!{['X!#qq~!#qqA!{[%a!{[8!xy2=N!xy+Y!xy'!zA$!xIC!$gwA!t52!{[&TO2S=Z!t@+[!t@9!#{#$!#qw6!$gwO<JQ!$UM'<L!$^:&O4S=\!tF$PO4S=]!{[-RQ!$Rc1!{[&!$Rc%!$RR%=^!tv%K!tv&!#rO>!y$$!$gw9cp!#5c&lp!y-0!#rZ6!y-K!#Ks1iQ<Yp+030!y%&b!y%9!vG1=Z!vG+_!vG,`!wj$!urC!$#k5!s`%!w%>95!w%2!t2'!#y'$!v~6!$gw\6mQ6l!$[q%kQ9>O4S=a!#K$+lO2S=b!s^1!$[q,^!#Ls'c!vD$g!vD%d!#x}29DQ5S!$Z@$!sb+HO2S=e!u~'9!'&D&S=fO4S=gO4S=!#Vp,!s+6J!',{'!$[tK!-LV%S=iO2Q8kO4!xV17Q6q!u8%j!$[j;m!$[j-=k!ta0=6Q6@!$hw%!uq+b!'-C'=l!t'%m!x>%L!x>&H!x>&L!|>6!$gw8!#7d$!$gw8=S!th%!$'`+=!$'`3!$gw'!#4-$p!sX%qQ!sP+=nQ=!$'k&=!$'k+=nQ=nO3eQ=qQ9OQ=S!$gw6!su%!$gw%!s3$!$gw,=TO3S=r!$gw%=T!$'k,=rQ=!$'k6dp!#8}&mp!~z0!#de1!~zP!#JA1!-T`+3!v%$sp+031!#3&%c!#I[+!zO-=jQ!xl595!xl+!x[%!xXB!$'u5!t2D!#90%n!$oy'!t:4Z!yl:!$gw\7VQ7U!'#8%TQ9bO4S=t!~%,mO2S=u!s^1!#3+,_!#3+'vQ=Z!u+$O4S=w!#3+3gQ5S!}M%!sb+IO2S=x!sG&<LQ!&}\%S=yO4S=zO!$gwB!'%?&!#3%K3!$gw'9>O4Q!#5S'=c!tc,5O2Q7Y!u<%{!#30;n!#30/|!th0!#30$86!%s~$!uT&9!'%f'=}!t'%~!xB%M!xB&I!xB&M!#<H6rQ=!$/q'!{#1op!#J&/!#ip+!|K,!|i2!|ZZcp!|_'Lp!|d%!tD$Hp!%t6'Q=iQ3wQ=nQ=Tp!#nO?Q=1p!,FwB!#TW%f@f?!$/q+=nQ9oQ<yO1S>0!$aK2y!$aK%y!$gt&>1!$/;~!$/;931!$e>%!vO$LOCS>2!$gt83O2!$gq$>3!$gq2>4!$/Y%LO1O2S>5O2S>6!$gq1<yO2S>7Q!#8{&!y:%!$gq0>7O2Q>0Q:3!vT$!$2o$>1Q>6Q:<Q>1e!s6$2Q>5!$gqVcO7S>8!$gq->8!$gqDg!$gqD>8!$gq'!v%/Q10Q>3!$gq2A!|^$>9O!$53/!yA%!$gq'<zO3S>:!$gq3>:!yL%>:!$gq~!$gq@31!$gq+!tv%;!yW/!yT&>3!$gq+>;!$gq@L!$6$1!#;;1!sI$Q=nO6!#w_$p+02Q!$gti]p!#3[&!#WM1!#wwYOp!#5,4!%Sc+!#w|8P!$gtA\!#|O-7^p!tv0Ap!%q>'Q7Z!#wl%5p!%q6DQ!#|@$!uOO!-xe$Qp!%q6'!#wa$E!#wa%!$],6!$6V1!w5~!w5B1zQ1P!$gw,!vsO!$gw$!vs~!vsTpB!$gz@;1!uS,!#~6@!$/_$!#~5G!#~&~!#~&$!$gz9;1!$$QH!$gz$!uB~!uBO!$$F5!$aN@<|!$bq<!$$,c<!&CH+><Q1jQ!$#9N!$gz+=4Q!#|{'!$`?'>!&C_?!uM&!#{Xa!t2A=6!t2=!#{?c!#zk$;>O4S>=Q!#zk@!$`z3!tT%!#zkF>>!#zk,=AQ!#sZ'!$`z'!tLA!uz&!#r70>?!tOB!#r7;!#qe$!$aA&!sn,!#qe^!$a0?!u6&!#qe0>@!tF%!#qeP=KQ!#o?'!$_b1!#mU$!&AO&!t,D!#mU;!#m'$!sn6!#m'b!#ld%lO4S>AQ!#ld@:u!#ld2>!/B%%!#ldP=WQ!#j2'!$[W'!t4&Y!t]'!u^$!t,C!#hH;!#gv%!sn4!#gvc!#gW%sO4S>!'YX,!#cT7:u!#gW2>D!tW%!#gWP!$h$4!#gW~!#gW4!$V@$bOIS>!$lv0!#g;%!v'$F!w/$!uVC!#g;5!s`%!ve>;=!#g;z!#f,7:t!#WD$=eQ=fO4S>GO4S>HQ1jQ!#cFN!$h$8!#cF;;5!#cF&>!-P_&ES>J!#cF2;5!#bD%S>KQ!sE+>IQ>J!#R2&I!#c;'>IQ>IO3eQ>K!#c;%!$h$5!#c;+!t&'!$h$,=TO3S>L!$h$%!#c;/>LQ>I!#c;~!#c;?!#Nq&!zY%cOIS>!+},&!wq%!xO&!#a}6;=!#c1c!t2D!#^X$!wR$!#c1y!#a{7:t!#a{$=xQ=yO4S>N!#vO%!#_5M!xG$!#_52!w-%!#_5~!#_5U:hQ>I!#_5|>I!$h$->6O2S>O!#Lk0!sN&!$h'>>6Q;LQ>9O4S>P!#Yy->I!$h-~!$h-D31!$h-%!#Y@4!$h-7!#Y+'S>Q!#Y/1!}<&!sL$Q>I!#Y/j!$h46!#U$~!#U$4!$h4$\OIS>R!#TmK!$h7$!#Xb~!#Xb~!#Xb~zQ1P!$h:,!#XbN!$h:$!#Xb~!#Xb\!$h=OiO4S>S!$h=2!$c7'Q!$c7+QQ!$_2~!$_2\Q!$_2~!$_22QO2S>!u4$!uCO!$_2~!$_2~!$_2<5<!$^}<>UO4S>!tA$!$^}|5<O2S>!uS$!#]]~!#]]5!$^}O>!+q&'>X!$^}w!$X:@>X!$^M5>Y!tF%!$^MY>W!$^M33!+C;+>Z!#JB25<!$]b&>Z!#J3%3!+C;+3w!sd$!$Hx3!vW$!$^B+!sk'!$Hx&>W!$^B$>[Q6PQ>W!$^B,>\!#@`&[Q3!+C;&>]!$^B~!$^BA!{r%!$^BJ!y?&!$^B~!,AR&!#ah`=:!w%%!$\-3!xM%!$\-;3vO2O1S>^O2S>_!yP,`!yP0!$\-'44!$[{%>aQ!sJ&!$[{=!'Lz'!t$+!$GP&>_O2!$Ws1>a!sM$!$Ws&!u-$!$Ws$3w!$Ws03wO3S>b!$Ws%!sD%S>!&KE&>bQ>_!z$'d!$Ws~!$WsA!z$%!$WsJ!xt&!#db1!%Lq%!$Wso>_O2S>f!$Ws&>gQ!$Ws,!t@,!$Ws{!u`&!#e41h!tF%!#e4F!xP$!#5^1_!$Ws<>^!$Ws,>iO2S>j!{O,k!#5y2>^!$W;&>k!zl'j!#Y-+jQ>j!#5y6_!$Ws/!sk'!#5y'_!$Ws$>lQ6PQ>_!$Ws,>!&Ex&>lQ>j!zw'n!$Ws~!$WsA!zw%!$WsG>f!$VY&>oQ!$VY,!x=D!$WsV>jO2S>p!t@+q!t@:!#in\!$WC@!zw%!#i]2r!tF%!#i]F!xP$!$WC0>j!$WC?>i!&@:$>s!$WF$>tO2S>u!$WF4>i!$WF4!sN+!#6t'u!$WF'!vj%vQ8QQ>i!$WF6>v!$WF&>u!$WF+>j!$WF$>wQ8UQ>j!$WF,>x!{-'wQ>u!{-'y!$WF~!$WFA!{-%!$WFG>p!$V+&>zQ!$V+,!xLD!$WFV>uO2S>{!t@+|!t@9!#nN]!$Vn@!{-&!#n=1!0=e%!#n=F!xP$!$Vn~!$VnK!xQ%!$VnG>{!$Vn&>~Q!$Vn&?0!w:$!urC!#nY5!s`%!w%>!$Vn~!xR$a!$Gm/>{!$V#&?1Q5QQ=gO4S?2Q!#hZ=5a!$S_-!$SN%?3!tv%!$SN\!#3l$!#4~1g02kBS?4Q;vQ>tO2O2S?5!#4u1!&M~-!#46$?4f!'k`&!|C$?6!s`%7Q!sc+!$y|&>t!sc5Q;yf0O2O2!sU/!#5a$?5O2Q?6Q4=Q>tg02k_Q>sQ8L!&`f~!&`f]8LO2S?8!$zCG?8!&`aS8L!$Bj$8L!$zKh3O2S?9O6Q9PQ!&Rl3?4Q9PQ!x9%!w_$e!$Wp+>uO3S?:!$Wp%>u!#s[,?:Q?5!#s[~!#s[G!#3w$!$Wc+!|pD!$Wce!t2D!#9M$!{9$!$Wc~Q=tQ!$W7'=vQ>{!$Vt&?;Q5QQ!$V70={Q!$TM1!#3v$!$TM&!$T<%?<!ts%!#t,F!xq$!#t,2!wX%!$T<~!$T<X?5Q>!z_$4p!#t,;3wp!#t,W?5Q9oQ>UO1S?=!$Mn2U!$Mn%U!$T<&?>Q!$Qy3>UO2S??Q!#7N&!vw%!#76%g02m=S?@Q17!#hQ$7!0nO'EQ17f2O1f1f0!%QP'1Jf3f2O2!s/%1O2O3S?A!#s-$!sI,2f1!sI%2f!/el%!ss$3O1!sA$!'Ci&?BQ?!%,o$7f4O1!t$$!sB&g02m[f2!tJ%f0n20!#cs&12!s-%0i2b2b!yF%bi2c2b!3\p$ci2d1!0={$dS?CQ!uR4?BpB112b!s+$c!s+$dS?Df0Q1?Q?5Q??Q47!#70&!uJ+!sC%!#G{'??O2O3dO4pB212SQ?=Q:3!wm$!#xA$!wO$!'Ll~!'Ll]5<O2S?E!#9XHE!+RWS5<!zT%5<!zT&!'M#a?>eQ!$Vw2!{|%!$Vw'>VO3S?F!$Vw3?F!tY%?F!$Vw~!$VwL!tv%Gp+!$Vw??G!$VwX!#:O%!sI$Q?5!$Vw~!$Vw~!$VwBQ!$Vw~!$Vw<!#t,$!#};~!#};~!#};VQ!$Vw~!$Vw$!vs~!vs/pB!$Vw~!$Vw9!#u|~!#u|$!$Vw~!$Vw0!#x@~!#x@;!$Vw@>X!$Vww!$Ta$!#wRN!$Vf+>\Q!#uG'!$VfI!u<&!$Vf~!+5X&!#s|`>>!#s|,>cQ!#p~'!$U?I!tS&!#o[0?!0^`%!#o[T!#o1$!$U?&!sn,!$U?{!u6&!#o10?!'ve%!#o1P>mQ!#lc'!$U?1!#jy$!$TO&!t,D!#jy;!#jO$!sn6!#jO\!$U-@!v=%!#jO1?J!tF%!#jOP>xQ!#gr'!$U-1!#f0%!$T>%!t,D!#f0;!#e^%!sn4!#e^]!$Tu@!v=&!#e^0?K!tF%!#e^P!$Tu-!$SO1!#ct%sO4S?L!uP$!t0C!#ct6L!u?B!$SO|!#cU$>GO4S?M!u6$!#c$M!$S08!#c$7Q?4Q8!+$X$JO2!#c''!,\{5;5!'26$?!'^=$!#KB$7Q!sQ+!#bq??O!#bq&!,]C2?N!#bq$?9O6Q;CQ8QQ;5!#qQ3?4Q;C!#^|'N!#^|+!uN%3S?P!$SY%!#^|0PQ?N!#^|/!$R3'!vt%!s2%!#\M7!$R3e!t2D!#]Y%N!#]Y|!#]:$!$Ql&!#\eOPQ?N!$Ql~!$Qln?N!#\e}N!$Ql$!$Qa7!vA$!|:'?CQ!#Y3'NQ:h!#Y3%:k!#Y32NO2Q:o!#Y'-!$NX&!$R00?N!$R0$!$P-@?N!$P-x!$N`x!#PK~!#PK~!#PK^!$N`~!#PK~!#PK<!$N`9!$NF2!#c3'!sM$000!s'$!sF$S!sF]i2e3KFR!zs$ei2f2KI!s2$fi2g4Hec!#4q$gi2h4_H1!su%hf1f0O2!sw-1!,0]&!t=%i2i3_H9!s3$i!sSEj3_H8!s3$j!sSEk3_H!4E%$k!sSEl3_H!va%l!sS+1!sS;m3_H!4Eg$m!sSEn3_H!4F-$n!sSEo3_H!#5/$o!sSEp3_H!w<%p!sSEq3_H!#ho$q!sSC!s+$\!sLH]!sL?!%=H'\!sR2!wL<r2FR!s2$r!sR'1!sR<s2HI!s2$s!usEt3H!4Kw%t!uMD+01A!|^+S!tV+!sU%0!u|80!sL%i2u1x!t$+!sQ$12u!sQ11!tN2!sL92!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLCi2v4Herr!s4$vi2w3Hlo!s3$wi2x3Htp!s3$xi2y5Henv!s]%y!s+$Bi2z1P!s1$zi2{3s1!#3X${i2|3s!#8B%|i2}2s!#7y$}i2~2s!#7X$~i302s7pB0130i312s!|q$31i322s5!s2$2i332s4!s2$3i342s3!s2$4i353s2!tv$35i363s1!s3%6i373s0!s3%7i383ra!s3%8i392st!s2$9i3:2Σ!s2$:i3;3Σ!t{$3;i3<2m!u<$3<i3=1m!s1$=!u$$`!s+$Yi3>2!vA%3>i3?2!v@%3?i3@2g!s2%@i3A2s!s2%Ai3B1K!s1$Bi3C2O!t8%Ci3D2!w=%3Di3E4file!s4$!+4M$Uo").
Qed.

(** ** gzclose_r's contract *)

(** gzclose_r's post, as [call_contract_A] states it, with the budget since the entry's [Σ0]. *)
Definition gc_Q (g : G) (file : Z) (Σ0 : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl)
    (s : St) (m : mem) (lo : Z) : option G * Z -> St -> config -> Prop :=
  fun r s' cf' => exists Σ' : rts RT,
    ASTA RT Σ' (fun _ => True) (gc_post Σ' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) file r s')
      cf'
    /\ rt_frames RT Σ' = rt_frames RT Σ0 /\ rt_credit RT Σ0 - cr_of FGzclose_r <= rt_credit RT Σ'
    /\ rt_sp0 RT Σ' = rt_sp0 RT Σ0 /\ rt_vsh RT Σ' = rt_vsh RT Σ0
    /\ (length (rt_live RT Σ') <= length (rt_live RT Σ0) + lv_of FGzclose_r)%nat
    /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ') (owned (Some g)) (owned (fst r)).

(** From gz_error's entry (the buffers gone, what the gz layer owns the state block, the message and the path) to
    gzclose_r's post: gz_error(state, Z_OK, NULL), free(path), close(fd), free(state), the result. *)
Lemma gc_tailA : forall (g : G) (file : Z) (Σ0 Σ : rts RT) (st : St) (PMc : Model -> Prop) (mo0 : Model) (cf : config)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s : St) (m : mem) (lo : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> g_mode g = GZ_READ ->
  GzReadContracts.gz_er (Some g) ->
  Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
    (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)]) ->
  (forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63) ->
  env c s m (owned (Some g)) sp tp lo -> tp = wz TP_A -> rd_eof s (g_fd g) ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> bv_unsigned sp mod 16 = 0 -> call_ok RT Σ0 m sp lo ->
  bv_unsigned sp <= rt_ceil RT Σ0 -> rt_vsh RT Σ = rt_vsh RT Σ0 ->
  (length (rt_frames RT Σ0) + fk_of FGzclose_r <= FRAMES_MAX)%nat -> cr_of FGzclose_r <= rt_credit RT Σ0 ->
  Z.of_nat (length (rt_live RT Σ0)) + Z.of_nat (lv_of FGzclose_r) <= LIVE_MAX ->
  mat_stable PMc -> fdfs_only PMc ->
  ASTA RT Σ (WalkA.pin PMc mo0)
    (gc_atX 0xa5738 0x889f8 (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0) (wz 2147450880)
       (wz (g_err g)) (addr (g_self g)) (owned (Some g))
       ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA asegs node nstep obsF (gc_tail g) st
    (gc_Q g file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hlv_e Hcr_e Hfk_e Hnobs AF Hrd_frame Hlaws client Hstk_rt Hstk_c Hstk_e Hstk_f Hcpc_c Hcpc_f Hpc_e cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g file Σ0 Σ st PMc mo0 cf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo nxt inp outp start skip
         how eof past rst pad0 pad1 HA0 HA1 Hgok Hmode Her HOr Hmr Henv0 Htp Hrd0 Hlo Hsp Hcall Hceil Hvs Hfk Hcr Hlvr Hms
         Hfd HA.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gc_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof (Hcpc_f) as Ecf. pose proof (Hcpc_c) as Ecc.
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & Hfdp & Herrv & _ & _ & Hmok & _).
  destruct (asta_eq RT Σ _ _ cf HA) as (ms & Hat & HAe).
  destruct Hat as (m1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> &
                   (-> & -> & ->) & Hfc & HI & [Bcr Blen] & FR & Hhead & Hpcs).
  pose proof HI as (_ & Hfrm1 & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & HecI).
  (* errno's cell lies in the image, below the frame (close's footprint) *)
  pose proof (af_sp0_range RT AF Σ m1 HART1) as Hsp0r.
  assert (HXf3 : forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp ->
                   outside ERRNO_IV (bv_unsigned x)).
  { intros x Hx. unfold ERRNO_IV, TP_A. cbn [outside]. split; [|exact I]. unfold SEGTOP_A in Hsp0r. lia. }
  (* gz_error(state, Z_OK, NULL) *)
  unfold gc_tail. rewrite (gbind_mbind _ _ (gz_error gops g Z_OK None)).
  pose proof (HERR g Z_OK None 0 [(fst (g_path g), zlen (snd (g_path g)) + 1)] nxt inp outp start skip how eof past rst
                pad0 pad1 ltac:(unfold in_int, Z_OK; lia) ltac:(unfold in_int; lia) HA0 ltac:(unfold GZ_STATE_SIZE; lia)
                Hplen (or_introl eq_refl) ltac:(cbn; lia) HOr Hmok Hmr) as HE.
  cbv zeta in HE. rewrite Hpc_e in HE.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HAe.
  { exact HE. }
  { exact (gcI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI Htp). }
  { split; [exact Hhead|]. split; [exact Hpcs|]. split; [reflexivity|].
    split; [rewrite gzw_wz; reflexivity| reflexivity]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc. }
  { exact (pin_fdfs_only PMc mo0 Hfd). }
  { exact (pin_mat_stable PMc mo0 Hms). }
  { exact HART1. }
  { exact (gcI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ Hvs) as Ec. lia. }
  { rewrite Efr1. lia. }
  { lia. }
  { lia. }
  intros g' st1 cf1 (Σ1 & HAs1 & Hfr1 & Hcr1 & Hsp01 & Hvs1 & Hlv1 & Hlk1).
  (* gz_error's result: no message, the rest of the handle g's *)
  destruct (asta_eq RT Σ1 _ _ cf1 HAs1) as (ms1 & [Hp1 _] & _).
  destruct Hp1 as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                   _ & _ & _ & _ & _ & HR1).
  destruct HR1 as ((h' & e' & msg' & Eg' & _ & _) & _ & Hnone & _).
  subst g'. pose proof (Hnone eq_refl) as En. change (msg' = None) in En. subst msg'. clear Hnone.
  cbv beta.
  change (implMA asegs node nstep obsF
            (gbind gops (gfree gops (Some (fst (g_path g)))) (fun _ =>
             gbind gops (c_close gops (g_fd g)) (fun rr =>
             gbind gops (gfree gops (Some (g_self g))) (fun _ =>
             gret gops (None, gc_val (g_err g) rr))))) st1
            (gc_Q g file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf1).
  rewrite (gbind_mbind _ _ (gfree gops (Some (fst (g_path g))))).
  (* to free(path)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
           (gc_atX 0xa5754 0x58868 (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) (wz (g_err g))
              (addr (g_self g)) (owned (Some g))
              [(g_self g, GZ_STATE_SIZE); (fst (g_path g), zlen (snd (g_path g)) + 1)]
              sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ1
               /\ (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + lv_of FGz_error)%nat)
              (gc_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr asegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAs1)).
  { intros ms [Hpost Haft].
    eapply (gcA_aE g h' e').
    7: exact (gc_after 0xa5738 _ _ _ _ _ _ [] _ sp gp tp lo c s st st1 m m1 Σ0 Σ Σ1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 _ _ ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI FR Hfr1 Hsp01 Hlk1 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf HecI) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - intros m2 a0' (_ & _ & _ & Hh2 & _). exact Hh2.
    - intros m2 Hk2. eapply (gc_path_keeps m1 m2 _ _ _ Hpcs _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms2 c2 Hat2 HA2.
  destruct Hat2 as (m2 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & -> & ->
                    & Hfc2 & HI2 & [Bcr2 Blen2] & FR2 & Hhead2 & _).
  pose proof HI2 as (_ & Hfrm2 & _ & HART2 & _ & _ & _ & _ & _ & Efr2 & Esp2 & _ & Hec2).
  destruct (gcI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI2 ltac:(left; reflexivity)) as (_ & _ & HAst2 & _).
  (* free(path) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] [] (fst (g_path g)) (zlen (snd (g_path g)) + 1)) as HF.
  rewrite Hcpc_f in HF.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA2.
  { exact HF. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gc_site_p|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gcI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI2 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc2. }
  { exact (pin_fdfs_only _ (cfg_model cf1) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf1) mat_stable_true). }
  { exact HART2. }
  { exact (gcI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI2 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ1 (eq_trans Hvs1 Hvs)) as Ec. lia. }
  { rewrite Efr2. lia. }
  { lia. }
  { lia. }
  intros u st2 cf2 (Σ2 & HA3 & Hfr2' & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  cbv beta. rewrite (gbind_mbind _ _ (c_close gops (g_fd g))).
  (* to close's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gc_atX 0xa5770 0xc4860 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) (wz (g_err g))
              (addr (g_self g)) (owned (Some g)) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0) + lv_of FGz_error)%nat)
              (gc_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HA3)).
  { intros ms [Hpost Haft].
    eapply (gcA_aP g h' e' _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    10: exact (gc_after 0xa5754 _ _ _ _ _ _ [] _ sp gp tp lo c s st1 st2 m m2 Σ0 Σ1 Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI2 FR2 Hfr2' Hsp02 Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec2) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - lia.
    - exact Hhead2.
    - intros m3 _. exact I.
    - split; lia. }
  intros ms3 c3 Hat3 HA4.
  destruct Hat3 as (m3 & v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & _).
  pose proof HI3 as (_ & Hfrm3 & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  (* close(fd) *)
  pose proof (HCLOSE [(g_self g, GZ_STATE_SIZE)] (g_fd g) ltac:(lia)) as HC. rewrite Hcpc_c in HC.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HA4.
  { exact HC. }
  { exact (gcI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { split; [exact (Hrd_frame _ _ _ _ _ _ _ _ Hfrm3 Hrd0)| split; [reflexivity| exact Hec3]]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gcI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ2 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros rr st3 cf3 (Σ3 & HA5 & Hfr3' & Hcr3 & Hsp03 & Hvs3 & Hlv3 & Hlk3).
  cbv beta. rewrite (gbind_mbind _ _ (gfree gops (Some (g_self g)))).
  (* to free(state)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ3 (fun _ => True) (cfg_model cf3) _
           (gc_atX 0xa577c 0x58868 (fun a0 _ _ => a0 = wz (addr (g_self g))) (gc_rcw rr) (wz (g_err g))
              (addr (g_self g)) (owned (Some g)) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ3 st3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ3
               /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0) + lv_of FGz_error)%nat)
              (gc_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf3 mat_stable_true (asta_pin RT Σ3 _ _ cf3 HA5)).
  { intros ms [Hpost Haft].
    eapply (gcA_aC g h' e' rr _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    6: exact (gc_after 0xa5770 _ _ _ _ _ _ ERRNO_IV _ sp gp tp lo c s st2 st3 m m3 Σ0 Σ2 Σ3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 gc_closeR rr ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr3' Hsp03 Hlk3 (fun _ H => H) HXf3 (fun _ _ _ HR => proj2 HR) Hpost Haft).
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m4 _. exact I.
    - split; lia. }
  intros ms4 c4 Hat4 HA6.
  destruct Hat4 as (m4 & w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F4 & fc4 & -> & ->
                    & Hfc4 & HI4 & [Bcr4 Blen4] & FR4 & _ & _).
  pose proof HI4 as (_ & _ & _ & HART4 & _ & _ & _ & _ & _ & Efr4 & Esp4 & Hlk4 & Hec4).
  destruct (gcI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI4 ltac:(left; reflexivity)) as (_ & _ & HAst4 & _).
  (* free(state) *)
  pose proof (Hfree [] [] (g_self g) GZ_STATE_SIZE) as HFs. rewrite Hcpc_f in HFs.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HA6.
  { exact HFs. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gc_site_s|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gcI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI4 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc4. }
  { exact (pin_fdfs_only _ (cfg_model cf3) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf3) mat_stable_true). }
  { exact HART4. }
  { exact (gcI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI4 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ0 Σ3 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs)))) as Ec. lia. }
  { rewrite Efr4. lia. }
  { lia. }
  { lia. }
  intros u' st4 cf4 (Σ4 & HA7 & Hfr4' & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4').
  cbv beta. rewrite gret_mret.
  apply (implMA_ret_evt RT AF nstep _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gc_post Σ4 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) file
              (None, gc_val (g_err g) rr) st4) cf4 mat_stable_true (asta_pin RT Σ4 _ _ cf4 HA7)).
  - intros ms [Hpost Haft].
    exact (gcA_aS g file rr (owned (Some g)) _ sp gp tp lo c s m m4 Σ0 Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             _ ms Henv0 Htp Hlo32 Herrv
             (gc_after 0xa577c _ _ _ _ _ _ [] _ sp gp tp lo c s st3 st4 m m4 Σ0 Σ3 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 (fun _ _ _ _ => True) u' ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI4 FR4 Hfr4' Hsp04 Hlk4' (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec4) Hpost Haft)).
  - intros c' H. destruct (asta_unpin RT Σ4 (fun _ => True) _ _ c' H) as [HA' _].
    exists Σ4. split; [exact HA'|].
    split; [rewrite Hfr4'; exact Efr4|]. split; [lia|]. split; [rewrite Hsp04; exact Esp4|].
    split; [exact (eq_trans Hvs4 (eq_trans Hvs3 (eq_trans Hvs2 (eq_trans Hvs1 Hvs))))|]. split; [lia|].
    exact (live_keep_trans _ _ _ _ _ _ _ Hlk4 Hlk4').
Qed.

(** A point inside gzclose_r, what the gz layer owns restated, the budget and the memory facts weakened. *)
Lemma gc_atP_conv : forall pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10
    s11 (Bud Bud' : Prop) hd (Pm Pm' : mem -> Prop) ms,
  O = O' -> (Bud -> Bud') -> (forall m1, Pm m1 -> Pm' m1) ->
  gc_atP pc Pa0 s1v s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud hd Pm ms ->
  gc_atP pc Pa0 s1v s2v A O0 O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud' hd Pm' ms.
Proof using.
  intros pc Pa0 s1v s2v A O0 O O' sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud Bud' hd Pm
         Pm' ms EO HB HP
         (m1 & ra & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & E & H1 & H2 & H3 &
          H4 & H5 & H6 & H7).
  subst O'. exists m1, ra, t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc.
  split; [exact E|]. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact (HB H4)|].
  split; [exact H5|]. split; [exact H6| exact (HP m1 H7)].
Qed.

Lemma gc_disj_forall : forall (L : list (Z * Z)) a n,
  Forall (fun jv => a + n <= fst jv \/ snd jv <= a) L -> disjoint_from L a n.
Proof using.
  induction L as [|[x y] L IH]; intros a n H; cbn; [exact I|].
  inversion H as [|? ? H1 H2]; subst. cbn [fst snd] in H1. split; [exact H1| exact (IH a n H2)].
Qed.

Lemma gc_disj_tail : forall l1 l2 : list (Z * Z), ivs_disjoint (l1 ++ l2) -> ivs_disjoint l2.
Proof using. induction l1 as [|iv l1 IH]; intros l2 H; [exact H|]. cbn in H. exact (IH l2 (proj2 H)). Qed.

(** What inflateEnd's call needs of a read handle with buffers (plain GzR/PCloseR's [pcr_nz] facts). *)
Lemma gc_iend_pre : forall (g : G) (pi po : ptr) (i : IS),
  s_z (g_strm g) = ZInf i -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po -> g_size g <> 0 ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  owned (Some g) = ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) ++ iblocks i
  /\ disj_all ((addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)
               :: fp_of addr (iblocks i))
       [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
        (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))]
  /\ owned_in addr ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                    :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
       [(addr (g_self g) + GZ_OFF_STRM, addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE)]
  /\ Forall (fun iv => addr (g_self g) + GZ_OFF_STRM + ZSTREAM_SIZE <= fst iv \/ snd iv <= addr (g_self g) + GZ_OFF_STRM)
       (fp_of addr (iblocks i))
  /\ Forall (fun iv => 0 < fst iv) (fp_of addr (iblocks i))
  /\ (forall sp', kx_off addr (((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g)))
                                :: (po, zlen (b_data (g_out g))) :: (fst (g_path g), zlen (snd (g_path g)) + 1)
                                :: msg_allocs g) ++ iblocks i) sp'
                    [(addr (g_self g), addr (g_self g) + GZ_OFF_STRM);
                     (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))])
  /\ (forall iv, In iv (fp_of addr (iblocks i)) -> In iv (fp_of addr (owned (Some g)))).
Proof using Hlv_e Hfk_e lv_of fk_of.
  intros g pi po i Ez Ein Eout Hsz Hdisj Hrng.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself Downed]. cbn [fst snd] in Dself. rewrite Forall_forall in Dself.
  assert (Hib : forall iv, In iv (fp_of addr (iblocks i)) -> In iv (fp_of addr (gz_owned dblocks iblocks g))).
  { intros iv Hiv. unfold gz_owned, z_allocs. rewrite Ez. unfold fp_of in Hiv |- *. rewrite map_app.
    apply in_or_app. right. cbn [map]. right. rewrite map_app. apply in_or_app. right. exact Hiv. }
  assert (Hpin : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                   (fp_of addr (gz_owned dblocks iblocks g))).
  { exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Dpath : Forall (fun jv => addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1) <= fst jv
                                    \/ snd jv <= addr (fst (g_path g))) (fp_of addr (iblocks i))).
  { unfold gz_owned, z_allocs in Downed. rewrite Ez in Downed. unfold fp_of in Downed |- *. rewrite map_app in Downed.
    apply gc_disj_tail in Downed. cbn [map ivs_disjoint] in Downed. destruct Downed as [Dp _].
    rewrite map_app in Dp. apply Forall_app in Dp. destruct Dp as [_ Dp]. cbn [fst snd] in Dp. exact Dp. }
  split.
  { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, buf_allocs, msg_allocs. rewrite Ez, Ein, Eout.
    replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hsz).
    destruct (g_msg g) as [[p bs]|]; reflexivity. }
  split.
  { pose proof (Dself _ Hpin) as Dp. cbn [fst snd] in Dp.
    unfold disj_all. constructor; [|constructor; [|constructor]]; cbn [fst snd disjoint_from].
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB; lia|]. apply gc_disj_forall. rewrite Forall_forall.
      intros jv Hj. pose proof (Dself _ (Hib _ Hj)) as Dj. unfold GZ_OFF_STRM, GZ_STATE_SIZE in *. lia.
    - split; [unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE in *; lia|].
      apply gc_disj_forall. rewrite Forall_forall in Dpath |- *. intros jv Hj. pose proof (Dpath _ Hj). lia. }
  split.
  { apply Forall_cons; [| apply Forall_nil]. exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE).
    split; [cbn [fp_of map fst snd]; left; reflexivity|].
    cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE. lia. }
  split.
  { rewrite Forall_forall. intros jv Hj. pose proof (Dself _ (Hib _ Hj)) as Dj.
    unfold GZ_OFF_STRM, ZSTREAM_SIZE, GZ_STATE_SIZE in *. lia. }
  split.
  { pose proof Hrng as R. rewrite Forall_forall in R |- *. intros jv Hj.
    assert (Hj' : In jv (gz_fp addr dblocks iblocks g)).
    { change (In jv ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (Hib _ Hj). }
    exact (proj1 (R _ Hj')). }
  split.
  { intros sp'. unfold kx_off. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; left;
      (apply Forall_cons; [| apply Forall_nil]).
    - exists (addr (g_self g)), (addr (g_self g) + GZ_STATE_SIZE). split; [cbn [fp_of map app fst snd]; left; reflexivity|].
      cbn [fst snd]. unfold GZ_OFF_STRM, GZ_STATE_SIZE. lia.
    - exists (addr (fst (g_path g))), (addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1)).
      split; [cbn [fp_of map app fst snd]; right; right; right; left; reflexivity|]. cbn [fst snd]. lia. }
  intros iv Hiv. right. exact (Hib iv Hiv).
Qed.

(** A read handle without buffers: gz_error at once. *)
Lemma gc_zA : forall (g : G) (Σ : rts RT) (PMc : Model -> Prop) (cf : config)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
    (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> g_mode g = GZ_READ -> g_size g = 0 ->
  GzReadContracts.gz_er (Some g) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  GzContracts.cstr asegs m (addr (fst (g_path g))) (snd (g_path g)) ->
  env_A Σ c s m (owned (Some g)) sp tp lo -> rd_eof s (g_fd g) -> errno_cellA m ->
  rw_cells asegs m (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk_of FGzclose_r <= FRAMES_MAX)%nat -> cr_of FGzclose_r <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzclose_r) <= LIVE_MAX ->
  ASTA RT Σ (WalkA.pin PMc (cfg_model cf))
    (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc 0xa5664 m)) cf ->
  implMA asegs node nstep obsF (gzclose_r gops (Some g)) s
    (gc_Q g (addr (g_self g)) Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hlv_e Hcr_e Hfk_e Hnobs AF Hrd_frame Hlaws client Hstk_rt Hstk_c Hstk_e Hstk_f Hcpc_c Hcpc_f Hpc_e cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g Σ PMc cf ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c
         s lo nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmode Hsz0 Her Hdisj Hrng Hcs Henv Hrd
         Hec Hhead Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HT.
  pose proof Henv as [Henv0 [Htp _]].
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself _]. cbn [fst snd] in Dself.
  assert (HOr : Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
                  (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)])).
  { constructor; [|constructor]. rewrite Forall_forall in Dself. apply Dself.
    exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { change (In (addr p, addr p + (zlen bs + 1))
                ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
    pose proof (R _ Hin) as R'. cbn [fst snd] in R'. unfold zlen in R'. lia. }
  destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hz0 & _).
  pose proof (Hz0 Hsz0) as Ezn.
  assert (EO : owned (Some g)
               = (g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g).
  { cbn [GzContracts.owned]. unfold gz_allocs, gz_owned, z_allocs, msg_allocs. rewrite Hsz0, Ezn.
    replace (0 =? 0) with true by reflexivity. cbn [app]. rewrite app_nil_r. reflexivity. }
  assert (Hpo : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                  (fp_of addr (owned (Some g)))).
  { right. exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  apply (gc_model_z g); [exact Hmode| exact Hsz0|].
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (gc_atX 0xa5738 0x889f8 (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
              (wz 2147450880) (wz (g_err g)) (addr (g_self g)) (owned (Some g))
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
              sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ))%nat)
              (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g))))
           cf Hms HT).
  { intros ms <-.
    eapply evt_cut; [exact (gcA_w0 g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc m c s lo Σ nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hmode
                              ltac:(lia) Henv Hhead Hlo HART Hcall Hfc Hec)|].
    intros ms1 H1.
    eapply evt_cut; [exact (gcA_wZ g _ _ _ sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ ms1
                              Hsz0 H1)|].
    intros ms2 H2.
    eapply (gcA_w10 g (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt inp outp
             start skip how eof past rst pad0 pad1 _ _ ms2 HA0 HA1 ltac:(lia)).
    apply (gc_atP_conv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ True _ _
             (keeps asegs (fp_of addr (owned (Some g))) m) _ ms2 EO); [intros _; split; lia| |exact H2].
    intros m1 Hk1. exact (gc_path_keeps m m1 _ _ _ Hcs Hpo Hk1). }
  intros ms3 c3 Hat3 HT3.
  apply (gc_tailA g (addr (g_self g)) Σ Σ s PMc (cfg_model cf) c3 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s
           m lo nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmode Her HOr Hmr Henv0 Htp Hrd Hlo Hsp
           Hcall Hceil eq_refl Hfk Hcr Hlvr Hms Hfd).
  eapply asta_mono; [exact HT3|]. intros x <-. exact Hat3.
Qed.

(** A read handle with buffers: inflateEnd, free(out), free(in), then the tail. *)
Lemma gc_nzA : forall (g : G) (pi po : ptr) (i : IS) (Σ : rts RT) (PMc : Model -> Prop) (cf : config)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z)
    (nxt start skip how eof past rst ni no ti to ao : Z) (pad0 pad1 p1 p2 : list byte),
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> gz_ok g -> g_mode g = GZ_READ -> g_size g <> 0 ->
  s_z (g_strm g) = ZInf i -> b_ptr (g_in g) = Some pi -> b_ptr (g_out g) = Some po ->
  GzReadContracts.gz_er (Some g) ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  GzContracts.cstr asegs m (addr (fst (g_path g))) (snd (g_path g)) ->
  rw_cells asegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  zri m (addr (g_self g) + GZ_OFF_STRM) i ->
  env_A Σ c s m (owned (Some g)) sp tp lo -> rd_eof s (g_fd g) -> errno_cellA m ->
  rw_cells asegs m (addr (g_self g))
    (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk_of FGzclose_r <= FRAMES_MAX)%nat -> cr_of FGzclose_r <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzclose_r) <= LIVE_MAX ->
  ASTA RT Σ (WalkA.pin PMc (cfg_model cf))
    (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc 0xa5664 m)) cf ->
  implMA asegs node nstep obsF (gzclose_r gops (Some g)) s
    (gc_Q g (addr (g_self g)) Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR HIEND Hfree Hlv_e Hcr_e Hcr_e0 Hfk_e Hnobs AF Hrd_frame Halign Hzri Hlaws client Hstk_rt Hstk_c Hstk_e Hstk_f Hstk_i Hcpc_c Hcpc_f Hpc_e end_stack cstack_of cpc_of pc_of gbind_mbind gret_mret.
  intros g pi po i Σ PMc cf ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo nxt start skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 HA0 HA1 Hgok Hmode Hsz Ez Ein Eout
         Her Hdisj Hrng Hcs Hzs ZR Henv Hrd Hec Hhead Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HT.
  laws.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hlo32 : lo + 32 <= bv_unsigned sp) by lia.
  assert (Esp32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gc_sp32; lia).
  assert (Esp16 : bv_unsigned (wz (bv_unsigned sp + -32)) mod 16 = 0).
  { rewrite Esp32. replace (bv_unsigned sp + -32) with (bv_unsigned sp + (-2) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hsp. }
  assert (Hrt32 : lo + 32 + RT_STACK <= bv_unsigned sp) by (unfold RT_STACK; lia).
  pose proof Henv as [Henv0 [Htp _]].
  pose proof Hgok as Hgok'. gz_ok_parts Hgok'.
  pose proof Hdisj as D.
  change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g)))
    in D.
  destruct D as [Dself _]. cbn [fst snd] in Dself.
  assert (HOr : Forall (fun iv => addr (g_self g) + 248 <= fst iv \/ snd iv <= addr (g_self g))
                  (fp_of addr [(fst (g_path g), zlen (snd (g_path g)) + 1)])).
  { constructor; [|constructor]. rewrite Forall_forall in Dself. apply Dself.
    exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hmr : forall p bs, g_msg g = Some (p, bs) -> 0 < addr p < 2 ^ 63).
  { intros p bs E. pose proof Hrng as R. rewrite Forall_forall in R.
    assert (Hin : In (addr p, addr p + (zlen bs + 1)) (gz_fp addr dblocks iblocks g)).
    { change (In (addr p, addr p + (zlen bs + 1))
                ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) :: fp_of addr (gz_owned dblocks iblocks g))).
      right. exact (in_fp addr _ (p, zlen bs + 1) (in_owned_msg dblocks iblocks g p bs E)). }
    pose proof (R _ Hin) as R'. cbn [fst snd] in R'. unfold zlen in R'. lia. }
  destruct (gc_iend_pre g pi po i Ez Ein Eout Hsz Hdisj Hrng) as (EO & HKx & HOS & HSEP & HIP & HKO & Hib).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  assert (Hpo : In (addr (fst (g_path g)), addr (fst (g_path g)) + (zlen (snd (g_path g)) + 1))
                  (fp_of addr (owned (Some g)))).
  { right. exact (in_fp addr _ _ (in_owned_path dblocks iblocks g)). }
  assert (Hin240 : In (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE) (fp_of addr (owned (Some g))))
    by (left; reflexivity).
  apply (gc_model_nz g pi po i); [exact Hmode| exact Hsz| exact Ez| exact Ein| exact Eout|].
  rewrite (gbind_mbind _ _ (gi_end gops i)).
  (* to inflateEnd's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
           (gc_atX 0xa56d8 0xacb98 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) s2 (addr (g_self g))
              (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 True
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (keeps asegs (fp_of addr (owned (Some g))) m)) cf Hms HT).
  { intros ms <-.
    eapply evt_cut; [exact (gcA_w0 g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc m c s lo Σ nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1
                              HA0 HA1 Hmode ltac:(lia) Henv Hhead Hlo HART Hcall Hfc Hec)|].
    intros ms1 H1. exact (gcA_wI g _ _ _ sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ ms1
                            Hsz ltac:(lia) H1). }
  intros ms1 c1 Hat1 HT1.
  destruct Hat1 as (m1 & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & -> & ->
                    & Hfc1 & HI1 & _ & FR1 & Hhead1 & Hk1).
  pose proof HI1 as (_ & _ & _ & HART1 & _ & _ & _ & _ & _ & Efr1 & Esp1 & _ & Hec1).
  assert (ZS1 : rw_cells asegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { apply (rw_cells_agree asegs m m1 _ _ Hzs). rewrite zs_head_size.
    change (Z.of_nat (Z.to_nat ZSTREAM_PUB)) with 48.
    eapply keeps_agree_iv; [exact Hk1| exact Hin240| unfold GZ_OFF_STRM; lia| unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia]. }
  assert (ZR1 : zri m1 (addr (g_self g) + GZ_OFF_STRM) i).
  { apply (Hzri m m1 _ i ZR). eapply keeps_sub; [exact Hk1|]. apply not_outside_sub. constructor.
    - exists (addr (g_self g), addr (g_self g) + GZ_STATE_SIZE). split; [exact Hin240|].
      cbn [fst snd]. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE, GZ_STATE_SIZE. lia.
    - apply Forall_forall. intros iv Hiv. exists iv. split; [exact (Hib iv Hiv)| lia]. }
  pose proof (gc_path_keeps m m1 _ _ _ Hcs Hpo Hk1) as Hcs1.
  (* inflateEnd(&state->strm) *)
  pose proof (HIEND ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
                     :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
                (addr (g_self g) + GZ_OFF_STRM) ni (s_ain (g_strm g)) ti no ao to i p1 p2 _ HKx HOS HSEP
                ltac:(unfold GZ_OFF_STRM; lia) ltac:(unfold GZ_OFF_STRM; clear - HA8; Z.div_mod_to_equations; lia) HIP)
    as IC.
  pose proof (gcI_eqO _ _ _ _ _ _ _ _ _ _ _ _ _ EO HI1) as HI1'.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  16: exact HT1.
  { exact IC. }
  { exact (gcI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI1' Htp). }
  { split; [exact ZS1|]. split; [exact ZR1|]. split; [reflexivity| exact (HKO _)]. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc1. }
  { exact (pin_fdfs_only PMc (cfg_model cf) Hfd). }
  { exact (pin_mat_stable PMc (cfg_model cf) Hms). }
  { exact HART1. }
  { exact (gcI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI1 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. lia. }
  { lia. }
  { lia. }
  { lia. }
  intros rc st2 cf2 (Σ2 & HT2 & Hfr2 & Hcr2 & Hsp02 & Hvs2 & Hlv2 & Hlk2).
  apply implMA_gret. cbv beta.
  rewrite (gbind_mbind _ _ (gfree gops (Some po))).
  (* to free(out)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf2) _
           (gc_atX 0xa56f4 0x58868 (fun a0 _ _ => a0 = wz (addr po)) (wz 2147450880) s2 (addr (g_self g))
              (owned (Some g))
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ <= rt_credit RT Σ2 /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ))%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr asegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply (gcA_aI g (owned (Some g)) _ _ (addr (g_self g) + GZ_OFF_STRM)).
    9: exact (gc_after 0xa56d8 _ _ _ _ _ _ [] _ sp gp tp lo c s s st2 m m1 Σ Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (fun (rc0 : Z) (_ : St) (m' : mem) (a0' : word) =>
                   a0' = gzw rc0
                   /\ rw_cells asegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                   /\ (exists j, rw_cells asegs m' (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j]))
                rc ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI1' FR1 Hfr2 Hsp02 Hlk2 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec1) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_OFF_STRM. lia.
    - exact Hhead1.
    - intros m2 Hk2. eapply (gc_path_keeps m1 m2 _ _ _ Hcs1 _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms3 c3 Hat3 HT3.
  destruct Hat3 as (m3 & v0 & v1 & v2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & v3 & v4 & v5 & v6 & F3 & fc3 & -> & ->
                    & Hfc3 & HI3 & [Bcr3 Blen3] & FR3 & Hhead3 & Hcs3).
  pose proof HI3 as (_ & _ & _ & HART3 & _ & _ & _ & _ & _ & Efr3 & Esp3 & _ & Hec3).
  destruct (gcI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI3 ltac:(left; reflexivity)) as (_ & _ & HAst3 & _).
  (* free(out) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
                ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) po (zlen (b_data (g_out g)))) as HFo.
  rewrite Hcpc_f in HFo.
  eapply (implMA_callAu RT nstep Hnobs env frame addr cl_live cl_frames).
  17: exact HT3.
  { exact HFo. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gc_site_o|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gcI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI3 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc3. }
  { exact (pin_fdfs_only _ (cfg_model cf2) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf2) mat_stable_true). }
  { exact HART3. }
  { exact (gcI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI3 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ Σ2 Hvs2) as Ec. lia. }
  { rewrite Efr3. lia. }
  { lia. }
  { lia. }
  intros u st4 cf4 (Σ4 & HT4 & Hfr4 & Hcr4 & Hsp04 & Hvs4 & Hlv4 & Hlk4).
  cbv beta.
  (* to free(in)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ4 (fun _ => True) (cfg_model cf4) _
           (gc_atX 0xa5710 0x58868 (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) s2 (addr (g_self g))
              (owned (Some g))
              ([(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
               ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ <= rt_credit RT Σ4 /\ (length (rt_live RT Σ4) <= length (rt_live RT Σ))%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr asegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf4 mat_stable_true (asta_pin RT Σ4 _ _ cf4 HT4)).
  { intros ms [Hpost Haft].
    eapply (gcA_aO g (owned (Some g)) _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    9: exact (gc_after 0xa56f4 _ _ _ _ _ _ [] _ sp gp tp lo c s st2 st4 m m3 Σ Σ2 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 (fun _ _ _ _ => True) u ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI3 FR3 Hfr4 Hsp04 Hlk4
                (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec3) Hpost Haft).
    - exact HA0.
    - exact HA1.
    - left. reflexivity.
    - left. reflexivity.
    - unfold GZ_STATE_SIZE. lia.
    - exact Hhead3.
    - intros m2 Hk2. eapply (gc_path_keeps m3 m2 _ _ _ Hcs3 _ Hk2). Unshelve. right. right. left. reflexivity.
    - split; lia. }
  intros ms5 c5 Hat5 HT5.
  destruct Hat5 as (m5 & w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F5 & fc5 & -> & ->
                    & Hfc5 & HI5 & [Bcr5 Blen5] & FR5 & Hhead5 & Hcs5).
  pose proof HI5 as (_ & _ & _ & HART5 & _ & _ & _ & _ & _ & Efr5 & Esp5 & _ & Hec5).
  destruct (gcI_self _ _ _ _ _ _ _ _ _ _ _ _ (g_self g) HI5 ltac:(left; reflexivity)) as (_ & _ & HAst5 & _).
  (* free(in) *)
  pose proof (Hfree [(g_self g, GZ_STATE_SIZE)] ((fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) pi
                (zlen (b_data (g_in g)))) as HFi.
  rewrite Hcpc_f in HFi.
  eapply implMA_callAu0.
  17: exact HT5.
  { exact HFi. }
  { apply unwind_ok_ch. split; [rewrite unsigned_lit by lia; exact gc_site_i|].
    left. rewrite unsigned_lit by lia. rewrite Esp32. lia. }
  { exact (gcI_envA _ _ _ _ _ _ _ _ _ _ _ _ HI5 Htp). }
  { reflexivity. }
  { constructor. }
  { rewrite Esp32. lia. }
  { exact Esp16. }
  { exact Hfc5. }
  { exact (pin_fdfs_only _ (cfg_model cf4) fdfs_only_true). }
  { exact (pin_mat_stable _ (cfg_model cf4) mat_stable_true). }
  { exact HART5. }
  { exact (gcI_call_ok _ _ _ _ _ _ _ _ _ _ _ _ HI5 Hsp0 Hrt32 Htop Hsp). }
  { rewrite Esp32. pose proof (rt_ceil_vsh RT Σ Σ4 (eq_trans Hvs4 Hvs2)) as Ec. lia. }
  { rewrite Efr5. lia. }
  { lia. }
  { lia. }
  intros u' st6 cf6 (Σ6 & HT6 & Hfr6 & Hcr6 & Hsp06 & Hvs6 & Hlv6 & Hlk6).
  cbv beta.
  (* to gz_error's entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ6 (fun _ => True) (cfg_model cf6) _
           (gc_atX 0xa5738 0x889f8 (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
              (wz 2147450880) (wz (g_err g)) (addr (g_self g)) (owned (Some g))
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
              sp gp tp lo c s m Σ Σ6 st6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ <= rt_credit RT Σ6 /\ (length (rt_live RT Σ6) <= length (rt_live RT Σ))%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m1 => GzContracts.cstr asegs m1 (addr (fst (g_path g))) (snd (g_path g))))
           cf6 mat_stable_true (asta_pin RT Σ6 _ _ cf6 HT6)).
  { intros ms [Hpost Haft].
    eapply (gcA_w10 g (owned (Some g)) sp gp tp lo c s m Σ Σ6 st6 ra s0 s1 s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
              (addr pi) (addr po) start skip how eof past rst pad0 pad1 _ _ ms HA0 HA1 ltac:(lia)).
    eapply (gc_RtoP 0xa5710 _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m5 Σ Σ6 st6 ra s0 s1 s2 s3 s4
              s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gc_after 0xa5710 _ _ _ _ _ _ [] _ sp gp tp lo c s st4 st6 m m5 Σ Σ4 Σ6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 (fun _ _ _ _ => True) u' ms ltac:(apply bv_eq; vm_compute; reflexivity) Hlo32 HI5 FR5 Hfr6 Hsp06
                Hlk6 (fun _ _ => I) (fun _ _ => I) (fun _ _ Hf _ => errno_frame _ _ _ _ _ _ Hf Hec5) Hpost Haft).
    - left. reflexivity.
    - unfold head_cells. rewrite gz_head_size. change (Z.of_nat 136) with 136. unfold GZ_STATE_SIZE. lia.
    - exact Hhead5.
    - intros m2 Hk2. eapply (gc_path_keeps m5 m2 _ _ _ Hcs5 _ Hk2). Unshelve. right. left. reflexivity.
    - split; lia. }
  intros ms7 c7 Hat7 HT7.
  apply (gc_tailA g (addr (g_self g)) Σ Σ6 st6 (fun _ => True) (cfg_model cf6) c7 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8
           s9 s10 s11 c s m lo nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1 HA0 HA1 Hgok Hmode Her HOr
           Hmr Henv0 Htp Hrd Hlo Hsp Hcall Hceil (eq_trans Hvs6 (eq_trans Hvs4 Hvs2)) Hfk Hcr Hlvr mat_stable_true
           fdfs_only_true).
  eapply asta_mono; [exact HT7|]. intros msx <-. exact Hat7.
Qed.

(** ** gzclose_r's contract *)

Theorem gzclose_r_okA : gzclose_r_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                          env frame cl_live cl_frames RT nstep fk_of cr_of lv_of rd_eof.
Proof using Hcl_errno Hclkeep HCLOSE HERR HIEND Hfree Hlv_e Hcr_e Hcr_e0 Hfk_e Hnobs AF Hrd_frame Halign Hzri Hzrd Hlaws client Hstk_rt Hstk_c Hstk_e Hstk_f Hstk_i Hcpc_c Hcpc_f Hpc_e Hpc end_stack cstack_of cpc_of gbind_mbind gret_mret.
  unfold gzclose_r_stmtA, gz_contract_A, call_contract_A. intros f file Hapi.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv (Hat & Hrok & Hec) _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HA.
  rewrite Hpc in HA. pose proof (asta_pin RT Σ PMc _ cf HA) as HAp.
  assert (Hcr0 : 0 <= cr_of FGzclose_r) by lia.
  lazymatch goal with |- implMA _ _ _ _ _ _ ?Q _ => set (QQ := Q) end.
  (* NULL, or a handle not reading: Z_STREAM_ERROR *)
  assert (Hexit : (forall g, f = Some g -> g_mode g <> GZ_READ) ->
                  implMA asegs node nstep obsF (gret gops (f, Z_STREAM_ERROR)) s QQ cf).
  { intros Hn. rewrite gret_mret.
    apply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf) _
             (gc_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, Z_STREAM_ERROR) s) cf Hms
             HAp).
    - intros ms <-. exact (gcA_wexit f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                             s11 t3 t4 t5 t6 F fc m c s lo Σ Henv Hat Hrok Hec Hlo Hfc HART Hcall Hapi Hn).
    - intros c' H. destruct (asta_unpin RT Σ PMc _ _ c' H) as [HA' _]. unfold QQ.
      exists Σ. split; [exact (asta_true RT Σ PMc _ c' HA')|].
      split; [reflexivity|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
      exact (live_keep_refl _ _ _). }
  destruct f as [g|].
  2: { unfold gzclose_r. apply Hexit. intros g E. discriminate E. }
  destruct (Z.eq_dec (g_mode g) GZ_READ) as [Hmode|Hmode].
  2: { unfold gzclose_r.
       replace (negb (g_mode g =? GZ_READ)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact Hmode).
       cbv iota. apply Hexit. intros g' E. injection E as <-. exact Hmode. }
  (* a read handle *)
  destruct Hat as [Hf Ha0]. pose proof Hf as [[Hfile Hrel] Hok]. cbn in Hfile. subst file a0.
  destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]]. unfold GZ_STATE_SIZE in Hhi.
  destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                    p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
  pose proof (api_er (Some g) Hapi) as Her.
  pose proof (Hrok g eq_refl Hmode) as Hrd.
  pose proof Hmem as (_ & _ & _ & Hpm & _).
  pose proof Hgok as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hpc8 &
                      _).
  assert (Hcs : GzContracts.cstr asegs m (addr (fst (g_path g))) (snd (g_path g))) by exact (conj (proj1 Hpm) Hpc8).
  unfold QQ.
  destruct (Z.eq_dec (g_size g) 0) as [Hsz0|Hsz].
  - exact (gc_zA g Σ PMc cf ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m c s lo nxt inp outp start skip how eof past rst pad0 pad1 Hnz Hhi Hgok Hmode Hsz0 Her Hdisj Hrng Hcs
             Henv Hrd Hec Hhead Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr HAp).
  - destruct (Her g eq_refl Hmode) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hz1 & _).
    destruct (Hz1 Hsz) as [i Ez].
    pose proof Hfields as (Fin & Fout & _).
    destruct (Fin Hsz) as (pi & Ein & Einp).
    destruct (Fout (conj Hsz (or_introl Hmode))) as (po & Eout & Eoutp).
    subst inp outp.
    unfold gz_zstate in Hz. rewrite Ez in Hz. destruct Hz as (ZR & _ & _).
    exact (gc_nzA g pi po i Σ PMc cf ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
             t4 t5 t6 F fc m c s lo nxt start skip how eof past rst ni no ti to ao pad0 pad1 p1 p2 Hnz Hhi Hgok Hmode Hsz
             Ez Ein Eout Her Hdisj Hrng Hcs Hzs ZR Henv Hrd Hec Hhead Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk Hcr Hlvr
             HAp).
Qed.

End GzCloseR.
