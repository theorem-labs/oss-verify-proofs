(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface I_lift.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB GzKeepB KitB WalkB RtCalleesB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzIB Require Import IA_Calls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBS Require Import GzLeafB GzWalkAS.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_PGzclose_rB () := KReplay.lz_vm "#$a'K47Corelib4Init5Logic2or02I!s@8eq00!s@,7Numbers7BinNums1Z00K!sD?2!sD=8positive!sKI1!sKG3C46Stdlib5Lists4List2In!ul29Datatypes4list!tO/!sF81!vT<!s@:eq01C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B8RT_iface9ALLOC_RASI!t/n2Gz6GzDefs4gzst!xb/!v023sum!sE>!vO%!sF>prod00I45stdpp9bitvector;definitions2bv!yn@N!zl4!t/,6option00!wFz3rtsI4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00C!u{@7Z_to_bv!u>o3GzB<GzContractsB4TP_AC5!|C&6ZArith6BinInt1Z2le!sB<3add!u7A;bv_unsignedI!|O;!wmp!{+,5g_err!t&y4Z_OK!t%y;Z_MEM_ERROR!t0y<Z_DATA!t1~s;Z_BUF!t0&:!t0m4GzBS;PGzclose_rB8GzCloseR6gc_at!uEp!t;46gc_rcw!uG~!uG2s2b!wfy6g_self!#>-9x00C!#5595Riscv7Prelude5bvmap!sl83and!~8q3Lib6MState2MS!t$s5Frame3mkR!#@[?3K!#9kB2!tho6Common8PropExec7seg_rom!vvtImageA5bsegs!t's2FP4frm0!|F~!|F-3gcI!u8s4Step8rw_cellsI!z9sCells4cell00K!t'~1!#3Sq;!#?,,5keep!yQt4Exec3evt!yR~!yR-7gc_post!~CD1K!#F[@1!#9~~B6gc_valC!#6v68eq_ind_!#A/o!#Db38ERRNO_IV!x_s3Mem7mem_in!#Fto!#I4-ART!#94ystk!#;S+!#Q5$7ListDef6Forall00C!#Ml;fst!sC=snd!v-z7rt_live!#S>64incl!#On<nat!#M{{9rt_frames!#?F2Peano2le!vj>6length!sF23Nat3ad!vg{6rt_sp0!}/~sB9live_keep!t5s?GzLib!t8,;errno_cellA!t:s4KitB:keep_intro!t-x4keep!#CS?1!#WI<bool00!#RX<eq!#Hho!#Cn3v_sltiu!#Sd@9bv_!#Sb$K!#YBC1!sqAD!#Vh%_obligation_1!uu=b2z!sC=ltb!#W}Abv_wrap!#:_76!#:_$!#7Hr7ZBridgeBinr64!#W;'_lit!t9{6zr!t,$!#6V&9micromega;ZifyClasses7rew_iff!#D#n!#Bz2gz_fn06!t1~!t1&T!y+<6of_na!v'C5mkrel!sk34Znat5Nat2Z6inj_!#]%4!sH-9is_nonneg!tZ<>pow_po!sND2lt!{L=pow!#RW74True!#3A=:pow!tG&!#4,;:comparison!sp>7!sL%eI!vr5:ZM!v},!s\$!x]$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7B<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#V@=!uO%!smJ5!t_E7!w$<8B!uN&C!yQ@CZ!sT$Checker_soundK!#;y@1!sxA=!sx0C!z,<4f!#8Q};!#<K%_b2z!#]~@3Sem5alu64K!sN@5Instr5aluop05!#^zH4sext!#?&~9alu!#?+%!vgr8StepFast;sf_evt_step!v@Hinstr08K!v@Itree02!sSO1C!#qMX:fetch_wor!{GC2!t0Z8is_ecallI!vFM!#e\BDecodeC:d!s-$_any!xX|8sf_congTK!uuY>!#uN&result!#Xop!#Gd5addiw!#E\@8bv_swrap!#D-~!#3iK32!#3iM1!szFlow3!#hZ~c7w!w+%!~WN;!t^~c4v_or!#Ac<add_0!#^Uq!#gA&F!#Jm'!#M]&add!t:zD!t:7!yRN9!wJ~c6alu_or!y%N:!#fX~!#fX0exit!$0z73and!#j;~s3gzw!#Jh<op!#ZkrR?GzRead!tO+8rd_afte!$%Ey6g_mode!t'y7GZ_READ!vBr!#[k$6gzw_wz!#GsD6!wi~!wi$5gz_er!t4~!t4%rd_okK!#Qo<1!#R375Fals!#eG4!sC%9!sC$!#ZSr!$1?/how!t&y4LO!$1?z4GZIP!t%y8g_direct!wV83not!~F|siz!~Fz5s_ain!u/}trm!z^|eof!u/zx_hav!w8z3g_x!u,|nex!#^|=mul!xX|wan!{fz4g_fd!$GZ{_z!$@Yz3s_zK!u,~1!t'~03!v2r!#Bw-6msg_ok!zIzb_data!#3{{ou!#85|jun!v4z7g_again!#In~!#In+4gc_!$Dp~!$Dp,8!$BO$_0!#\0;3sum0!#vT<6modul!#{Sp!$A&+A!#uI-_!#XFr!xN-Z_ERRNO!u|A2!wZ~!wZ-9!wZ&m4!t>~!t>73!#{e=or!$^L=N!$U&B5bv_eq!uE~!uE75".
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Lemma land7_mod_b : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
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
  pose proof (bytes_at_ov_read bsegs mm _ _ 0 1 SH ltac:(cbn; lia)) as RD;
  rewrite Z.add_0_r in RD; cbn [firstn skipn] in RD; clear SH.

(** gzclose_r's four free sites (the returns after its calls of free) are allocation sites. *)
Lemma gc_site_o : In 0x8d06c ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gc_site_i : In 0x8d088 ALLOC_RAS.
Proof. unfold ALLOC_RAS. repeat (first [left; reflexivity | right]). Qed.

Lemma gc_site_p : In 0x8d0cc ALLOC_RAS.
Proof. ltac2:(KReplay.run1z (kr_t_PGzclose_rB ()) [] "##dUp%1p%2g0000S10g000JS11g000dS12g001BS13g001`S14Q14g002ES15Q!s4$!s%'5Q!s8Cg002jO1O1S16O1S17O1!s4%8!s,%9O1S1:!s;';!s/%!s$,Q13!t$7!tF8!s>+7O1S1<O1S1=!sp,S1>O1S1?O1S1@!t53S1AO3g003OS1BQ12Q1Ag003fS1C!s4$3!uX75Q1;O1S1D!sr3EQ!s]35!s%-!sU4F!sU:4!ug4:!sa1!si,G!si7!vI85Q19!s\'H!sq7IQ!uj<!s%+!s_8J!tR:!tL24!s54!sz%!y4$KO1S1L!sv%M!t#'N!s,%O!tC7P!vZ=!s2+!s_8Q!vP@!sn8!zp&R!su5!s{'S!uyC!s5+NO1S1T!s^'U!so3V!tl@!sU4WQ!zfB!s+%T!s^1!sd'X!sd7!sj/5!s84MO1S1Y!se%Z!s|7O1S1[!v+=!v{2ZO1S1\O1S1]!so7^!|^@!s5%!s_8_!ve=!uG/!tH$`!sg7a!v9:!u3/!s_8b!s_@!y+2!sD/L!sl/c!s,%d!t07e!xb:!s+/!s_8f!x]=!tZ2!tM&gO1S1h!so5i!z4C!sZ6j!u+=!s2+g!s]3O1S1k!~G=!s/2!wb/=!sc%l!sx5!t$,m!taC!v42!ss@n!~`@!|]8!s++K!so/o!t2=p!x/@!t82!sn-S1q!sq3r!ze=5Q!sU5s!vI@!u`2RO1S1t!si1!sq,u!#3{?!wH><O1S1vO1S1wO1S1xO1S1y!t49O1S1z!|5@!yQ/!ty-S1{!sl1|!vF=!sP2}!zf=!tJ5!u-$S1~!si/!sq+20!w4C!s%%!sd:1!tW:5!s2:x!s]%2!st7O1S23!{@:!te4!si=4!#4$B!ya5w!sr9!sx'5!sxC!su+!sx%Y!sc/6!s,%7!sy18!vV<!sP39!wfB26O1S2!#C:1S2;!s]:!t2%!sU4<!w>=!x3/!s5/5Q1v!sg,=O1S2>!s}1!sB'?!t':!xI12>O1S2@!sg7A!uC?!uI&!s_8B!v[@!tK/!#I:'S2C!sl3D!v;?2CO1S2E!sX1F!uh<!sP3G!~$=!s/+?!t_1!s_%H!uQC!#KE42!#HD'A!|u@!s8+!x>8g004FQ12O1O3S2JO3S2KO3S2LO3S2MO3S2NO3S2OO3S2PO3S2QO3S2RO3S2SO3S2TO3S2UO3S2VO3S2WO3S2XO3S2YO3S2ZO3S2[O3S2\O3S2]O3S2^O3S2_O3S2`O3S2aO3S2bO3S2cO3S2dO3S2eO3S2fO3S2gO3S2hO3S2iO3S2jO3S2kO3S2lO3S2mO3S2nO3S2oO3S2pO3S2qO3S2rO3S2sO3S2tO3S2uO3S2vO3S2wO3S2xO3S2yO3O3Q10Q11!vZ$EQ1AO3Q!#O1&Q2y!sE0F!sE3x!sE0G!sE3w!sE0I!sE3v!sE0J!sE3u!sE0P!sE3t!sE0Q!sE3s!sE0S!sE3r!sE0V!sE3q!sE0W!sE3p!sE0X!sE3o!sE0[!sE3n!sE0^!sE3m!sE0_!sE3l!sE0a!sE3k!sE0b!sE3j!sE0e!sE3i!sE0f!sE3h!sE0i!sE3g!sE0j!sE3f!sE0k!sE3e!sE0m!sE3d!sE0n!sE3c!sE0p!sE3b!sE0r!sE3a!sE0s!sE3`!sE0u!sE3_!sE0z!sE3^!sE0|!sE3]!sE0}!sE3\!sE/20!sE3[!sE01!sE3Z!sE03!sE3Y!sE04!sE3X!sE05!sE3W!sE08!sE3V!sE09!sE3U!sE0;!sE3T!sE0<!sE3S!sE0?!sE3R!sE0A!sE3Q!sE0B!sE3P!sE0D!sE3O!sE0!#5l3N!sE0!#5l3M!sE0H!sE3L!sE0!#633KO3g004f!sG&1!uQ4J!sG$5@!s6%O2O3!s$~!s$$!tK+g005ZO3eo").
Qed.

Lemma gc_site_s : In 0x8d104 ALLOC_RAS.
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

(** close's result relation ([GzLibContractsB.close_rd_cspecA]'s). *)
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
Hypothesis Hpc : pc_of FGzclose_r = 0x8cfd4.
Hypothesis Hpc_e : pc_of FGz_error = 0x88d4c.
Hypothesis Hcpc_f : cpc_of CFree = 0x58a6c.
Hypothesis Hcpc_c : cpc_of CClose = 0xc7168.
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
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
(** What the gz layer owns is 8-aligned (malloc chunks; PGzlookOkB takes the same law). *)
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
Local Notation gzf := (GzContracts.gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rd_after := (GzReadContracts.rd_after bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks rd_eof).
Local Notation rd_ok := (GzReadContracts.rd_ok rd_eof).
Local Notation FRC4 s2 s1 s0 ra := [C8 s2; C8 s1; C8 s0; C8 ra].

Local Ltac laws :=
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove
                       & Lcsep & Lcw).

(** errno's cell across a call with no client writes. *)
Lemma errno_frame : forall c s s' m m' sp, frame c s s' m m' sp [] -> errno_cellA m -> errno_cellA m'.
Proof using Hcl_errno Hclkeep Hlv_e Hfk_e lv_of fk_of client.
  intros c s s' m m' sp Hf [v Hv]. exists v. apply (rw_cells_agree bsegs m m' _ _ Hv).
  intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
  exact (Hclkeep c s s' m m' sp [] (TP_A - 164) 4 x Hf (Hcl_errno c s sp) ltac:(lia) I).
Qed.

Lemma implMA_gbind : forall {A B : Type} (c0 : M St A) (k : A -> M St B) s Q cf,
  implMA bsegs node nstep obsF c0 s (fun a s' cf' => implMA bsegs node nstep obsF (k a) s' Q cf') cf ->
  implMA bsegs node nstep obsF (gbind gops c0 k) s Q cf.
Proof using Hnobs gbind_mbind.
  intros A B c0 k s Q cf H. rewrite gbind_mbind.
  exact (implMA_bind bsegs node nstep obsF obsF_sym' obsF_trans' Hnobs c0 k s _ Q cf H (fun a s' cf' H' => H')).
Qed.

Lemma implMA_gret : forall {A : Type} (a : A) s (Q : A -> St -> config -> Prop) cf, Q a s cf ->
  implMA bsegs node nstep obsF (gret gops a) s Q cf.
Proof using gret_mret.
  intros A a s Q cf H. rewrite gret_mret.
  exact (implMA_ret bsegs node nstep obsF (fun mo => conj eq_refl eq_refl) a s Q cf H).
Qed.

(** A runtime callee by its [call_contract_Au], with nothing after it in the model action. *)
Lemma implMA_callAu0 : forall {A : Type} (act : @M St A) s (Q : A -> St -> config -> Prop) pc stk fk cr lv O X K O'
    pre Bs R (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (lo : Z) (Σ : rts RT) (PMc : Model -> Prop) (cf : config),
  call_contract_Au addr env frame cl_live cl_frames RT nstep pc stk fk cr lv O act X K O' pre Bs R ->
  unwind_ch m ra s0 sp ->
  env_A Σ c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  Forall (fun '(B, n) => 0 < n -> acc bsegs m B n /\ rng_class RT Σ B n) (Bs c s m sp) ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk <= FRAMES_MAX)%nat -> cr <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat lv <= LIVE_MAX ->
  ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 F fc pc m)) cf ->
  (forall r s' cf', (exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
         (fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O'
                       R r s' ms'
                     /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r)) -> Q r s' cf') ->
  implMA bsegs node nstep obsF act s Q cf.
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
  implMA bsegs node nstep obsF (gc_tail g) s Q cf -> implMA bsegs node nstep obsF (gzclose_r gops (Some g)) s Q cf.
Proof using Hnobs gbind_mbind gret_mret.
  intros g s Q cf Hm Hz H. unfold gzclose_r. rewrite Hm, Hz.
  replace (negb (GZ_READ =? GZ_READ)) with false by reflexivity. cbv iota.
  replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
  apply implMA_gbind. apply implMA_gret. exact H.
Qed.

Lemma gc_model_nz : forall (g : G) (pi po : ptr) (i : IS) s Q cf,
  g_mode g = GZ_READ -> g_size g <> 0 -> s_z (g_strm g) = ZInf i -> b_ptr (g_in g) = Some pi ->
  b_ptr (g_out g) = Some po ->
  implMA bsegs node nstep obsF (gbind gops (gi_end gops i) (fun _ => gret gops tt)) s
    (fun _ s1 cf1 => implMA bsegs node nstep obsF (gbind gops (gfree gops (Some po)) (fun _ => gfree gops (Some pi))) s1
       (fun _ s2 cf2 => implMA bsegs node nstep obsF (gc_tail g) s2 Q cf2) cf1) cf ->
  implMA bsegs node nstep obsF (gzclose_r gops (Some g)) s Q cf.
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
  /\ mem_inv bsegs m1 /\ ART RT Σ m1 /\ stk bsegs m1 lo (bv_unsigned sp + -32)
  /\ Forall (fun pn => In (addr (fst pn), snd pn) (rt_live RT Σ)) O
  /\ incl (cl_live c) (rt_live RT Σ) /\ incl (cl_frames c) (rt_frames RT Σ)
  /\ (length (rt_live RT Σ) <= length (cl_live c) + length O)%nat
  /\ rt_frames RT Σ = rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ live_keep addr (rt_live RT Σ0) (rt_live RT Σ) O0 O
  /\ errno_cellA m1.

(** At the frame push (the free stack lies above the image, so above errno's cell). *)
Lemma gcI_init : forall sp tp lo c s m (Σ : rts RT) O m1,
  env_A Σ c s m O sp tp lo ->
  munch [(bv_unsigned sp + -32, bv_unsigned sp)] m m1 -> wmono bsegs m m1 -> mem_inv bsegs m1 -> ART RT Σ m1 ->
  stk bsegs m1 lo (bv_unsigned sp + -32) -> lo + 32 <= bv_unsigned sp -> errno_cellA m -> 0x627000 <= lo ->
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
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -32) ->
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
  acc bsegs m1 (addr p) 248 /\ 0 < addr p /\ addr p + 248 <= rt_sp0 RT Σ - STACK_WIN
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
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  env_A Σ' c st' m2 O' (wz (bv_unsigned sp + -32)) tp lo -> frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  ART RT Σ' m2 -> mem_inv bsegs m2 -> stk bsegs m2 lo (bv_unsigned sp + -32) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O O' ->
  lo + 32 <= bv_unsigned sp -> errno_cellA m2 ->
  gcI sp tp lo c s m Σ0 O0 O' Σ' st' m2 /\ rw_cells bsegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao).
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  intros sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 rao s0o s1o s2o Xc HI FR He Hf HXc HXf HART Hmi Hst Efr Esp Hlk
         Hlo Hec2.
  laws.
  pose proof HI as (HenvI & _). pose proof (Lstk _ _ _ _ _ _ _ HenvI) as (Hlo0 & _ & _). clear HenvI.
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  assert (Es : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gc_sp32; lia).
  split; [exact (gcI_call sp tp lo c s m Σ0 O0 O O' Σ Σ' st st' m1 m2 Xc HI He Hf HXc HART Hmi Hst Efr Esp Hlk Hlo Hec2)|].
  apply (rw_cells_agree bsegs m1 m2 _ _ FR); intros x Hx; eapply Labove;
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
    /\ rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells bsegs m1 A hd /\ Pm m1.

(** At [pc] inside gzclose_r (not a callee's entry): the same, with a0 as [Pa0] says. *)
Definition gc_atP (pc : Z) (Pa0 : word -> Prop) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (Bud : Prop) (hd : list cell) (Pm : mem -> Prop) :
    machine_state -> Prop :=
  fun ms => exists (m1 : mem) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
                   (fc : bv 32),
    ms = MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pc) fc None m1 (seg_rom bsegs)
    /\ Pa0 a0 /\ frm0 fc /\ gcI sp tp lo c s m Σ0 O0 O Σ st m1 /\ Bud
    /\ rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ rw_cells bsegs m1 A hd /\ Pm m1.

(** At a callee's return [rac] to gzclose_r's frame (memory [m1] at the call): the world carried across, the kept
    regions [K] unchanged since [m1], and the callee's result [P] of the memory and a0. *)
Definition gc_atR (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (sp gp tp : word)
    (lo : Z) (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (P : mem -> word -> Prop) : machine_state -> Prop :=
  fun ms => exists (m2 : mem) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    ms = MS (mkR (wz rac) (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 (wz A) s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v
               s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz rac) fc None m2 (seg_rom bsegs)
    /\ frm0 fc /\ gcI sp tp lo c s m Σ0 O0 O Σ st m2
    /\ rw_cells bsegs m2 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) /\ keeps bsegs K m1 m2 /\ P m2 a0.

(** A callee's post at gzclose_r's frame, as [gc_atR]. *)
Lemma gc_after : forall {T : Type} (rac : Z) (s1v s2v : word) (A : Z) (O0 O : list (ptr * Z)) (O' : T -> list (ptr * Z))
    (Xc K : list (Z * Z)) (sp gp tp : word) (lo : Z) (c : Cl) (s st st' : St) (m m1 : mem) (Σ0 Σ Σ' : rts RT)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (R : T -> St -> mem -> word -> Prop) (r : T) ms,
  ret_pc (wz rac) = wz rac -> lo + 32 <= bv_unsigned sp ->
  gcI sp tp lo c s m Σ0 O0 O Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  rt_frames RT Σ' = rt_frames RT Σ -> rt_sp0 RT Σ' = rt_sp0 RT Σ -> live_keep addr (rt_live RT Σ) (rt_live RT Σ') O (O' r) ->
  (forall x, outside ERRNO_IV x -> outside Xc x) ->
  (forall x : word, bv_unsigned sp + -32 <= bv_unsigned x < bv_unsigned sp -> outside Xc (bv_unsigned x)) ->
  (forall m2 a0, frame c st st' m1 m2 (wz (bv_unsigned sp + -32)) Xc -> R r st' m2 a0 -> errno_cellA m2) ->
  gz_post bsegs (env_A Σ') frame (wz rac) (wz (bv_unsigned sp + -32)) gp tp (wz A) s1v s2v s3 s4 s5 s6 s7 s8 s9 s10 s11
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
  change (ART RT Σ' m2) in HART2. change (mem_inv bsegs m2) in Hmi2.
  change (stk bsegs m2 lo (bv_unsigned sp + -32)) in Hstk2.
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
  fun ms' => gz_post bsegs (env_A Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo ERRNO_IV []
               (fun r => owned (fst r)) (gc_R f file) r s' ms'
             /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms').

(** The epilogue at 0xa3b98: ra, s0..s2 back, the frame popped, the return. *)
Lemma gc_exit : forall (f : option G) (file : Z) (r : option G * Z) (O0 : list (ptr * Z)) (Σ0 Σ : rts RT)
    (rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (c : Cl) (s st : St) (m m1 : mem) (lo : Z)
    (ra t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  env c s m O0 sp tp lo -> tp = wz TP_A ->
  gcI sp tp lo c s m Σ0 O0 (owned (fst r)) Σ st m1 ->
  rw_cells bsegs m1 (bv_unsigned sp + -32) (FRC4 s2o s1o s0o rao) ->
  gc_R f file r st m1 a0 -> frm0 fc -> lo + 32 <= bv_unsigned sp ->
  evt bsegs (gc_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file r st)
    (MS (mkR ra (wz (bv_unsigned sp + -32)) gp tp t0 t1 t2 x0 x1 a0 a1 a2 a3 a4 a5 a6 a7 x2 s3 s4 s5 s6 s7 s8 s9 s10
             s11 t3 t4 t5 t6)
        F (wz 0x8d110) fc None m1 (seg_rom bsegs)).
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  intros f file r O0 Σ0 Σ rao s0o s1o s2o sp gp tp s3 s4 s5 s6 s7 s8 s9 s10 s11 c s st m m1 lo ra t0 t1 t2 x0 x1 a0
         a1 a2 a3 a4 a5 a6 a7 x2 t3 t4 t5 t6 F fc Henv0 Htp
         (Henv1 & Hfr1 & Hmi1 & HART1 & Hstk1 & Hlive1 & Hcl1 & Hcf1 & Hbd1 & _ & _ & _) FR HR Hfc Hlo.
  laws.
  pose proof (Lstk _ _ _ _ _ _ _ Henv0) as (Hlo0 & _ & _).
  assert (Hs32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply gc_sp32; lia).
  pose proof (stk_of_rw_cells bsegs _ _ _ FR) as Hsfr. cbn [cells_size csize Nat.add Z.of_nat] in Hsfr.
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
    apply (stk_merge bsegs m1 lo (bv_unsigned sp + -32) (bv_unsigned sp)); [exact Kstk| exact Ksfr| lia].
Qed.

(** ** The walk *)

(** NULL, or a handle not reading: Z_STREAM_ERROR, nothing touched. *)
Lemma gcA_wexit : forall (f : option G) (file : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σ : rts RT),
  env_A Σ c s m (owned f) sp tp lo ->
  GzContracts.at_file bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks f file s m a0 -> rd_ok f s ->
  errno_cellA m ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> frm0 fc -> ART RT Σ m -> call_ok RT Σ m sp lo -> api_ok f ->
  (forall g, f = Some g -> g_mode g <> GZ_READ) ->
  evt bsegs (gc_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo f file (f, Z_STREAM_ERROR) s)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              0x8cfd4 m).
Proof using Hlv_e Hfk_e lv_of fk_of AF Hzri Hzrd Hlaws client Halign.
  intros f file ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ Henv [Hf Ha0] Hrok Hec Hlo Hfc HART Hcall Hapi Hnr.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  subst a0. unfold entry_st.
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (keep_intro _ Hf) as Kf. clear Hf.
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kf, Kenv, KART, Kec.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  assert (Hk1 : keeps bsegs (fp_of addr (owned f)) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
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
  assert (Hal : addr (g_self g) mod 8 = 0) by (pose proof (Halign c s m _ sp tp lo (proj1 Kenv)) as Fal; cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; clear - KA Hal; lia).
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
  rw_cells bsegs m (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> ART RT Σ m -> call_ok RT Σ m sp lo -> frm0 fc -> errno_cellA m ->
  evt bsegs (fun ms => gc_atP 0x8d044 (eq (wz (g_size g))) (wz 2147450880) s2 (addr (g_self g)) (owned (Some g))
                         (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 True
                         (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
                         (keeps bsegs (fp_of addr (owned (Some g))) m) ms)
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc 0x8cfd4 m).
Proof using Hlv_e Hfk_e lv_of fk_of AF Hlaws client Halign.
  intros g ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
         nxt inp outp start skip how eof past rst pad0 pad1 HA0 HA1 Hmd Hsz Henv Hhead Hlo HART Hcall Hfc Hec.
  pose proof Henv as [Henv0 [Htp [Hlive [Hcl [Hcf Hbd]]]]].
  assert (Hal : addr (g_self g) mod 8 = 0) by (pose proof (Halign c s m _ sp tp lo Henv0) as Fal;
    cbn [GzContracts.owned gz_allocs fp_of map] in Fal; inversion Fal as [|? ? Hh _]; exact Hh).
  laws.
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as Hmi.
  pose proof Hcall as (Hst & Hsp0 & Hrt & Htop & _).
  pose proof (bv_unsigned_in_range 64 sp) as Rsp. unfold bv_modulus in Rsp. cbn in Rsp.
  pose proof Hst as (Hlo0 & _ & _).
  unfold RT_STACK in Hstk_rt, Hrt.
  assert (Hseg : 0x627000 <= lo) by (pose proof (af_sp0_range RT AF Σ m HART) as R0; unfold SEGTOP_A in R0; lia).
  pose proof (keep_intro _ Hec) as Kec. clear Hec.
  pose proof (Lssep _ _ _ _ _ _ _ Henv0) as Hssep.
  pose proof Hssep as Hss. cbn [GzContracts.owned gz_allocs fp_of map fst snd] in Hss. apply Forall_cons_iff in Hss.
  destruct Hss as [HsA _]. cbn [fst snd] in HsA. unfold GZ_STATE_SIZE in HsA.
  assert (Hin : In (addr (g_self g), GZ_STATE_SIZE) (rt_live RT Σ)) by (inversion Hlive; assumption).
  pose proof (keep_intro _ Henv) as Kenv. clear Henv.
  pose proof (keep_intro _ HART) as KART. clear HART.
  pose proof (keep_intro _ Hhead) as Khead. clear Hhead.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  unfold entry_st.
  carve_frame 32%nat Hst.
  apply (rw_cells_split_CB bsegs _ _ [] 32 junk [] [8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  do 7 zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
  lazymatch goal with Hm : mem_inv bsegs m1 |- _ => rename Hm into Hmi1 end.
  unfold keep in Kenv, KART, Khead, Kec.
  assert (HART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 (bv_unsigned sp + -32) KART); [lia| |exact WM].
    intros a Ha. apply MU. cbn [outside]. split; [|exact I]. intros Hin'. apply Ha. left. lia. }
  assert (Hk1 : keeps bsegs (fp_of addr (owned (Some g))) m m1).
  { apply (disj_all_keeps bsegs _ _ m m1 MU WM). unfold disj_all. refine (Forall_impl _ _ Hssep).
    intros [x y] Hxy. cbn [fst snd disjoint_from] in Hxy |- *. split; [lia| exact I]. }
  assert (Hhead1 : rw_cells bsegs m1 (addr (g_self g))
                     (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)).
  { eapply (rw_cells_transport bsegs _ m m1); [exact Khead| exact MU| exact WM|].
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
  zstep. zstep. brf KA; try (exfalso; rewrite land7_mod_b in KA; clear - KA Hal; lia).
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
  gc_atP 0x8d044 (eq (wz (g_size g))) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt bsegs (gc_atX 0x8d050 0x95608 (fun a0 _ _ => a0 = wz (A + 136)) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0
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
  gc_atP 0x8d044 (eq (wz (g_size g))) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 Bud hd Pm ms ->
  evt bsegs (gc_atP 0x8d088 (fun _ => True) (wz 2147450880) s2v A O0 O sp gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4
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
  In (A, kb) K -> A + Z.of_nat (cells_size hd) <= kb -> rw_cells bsegs m1 A hd ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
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
  apply (rw_cells_agree bsegs m1 m2 _ _ Hhd). eapply keeps_agree_iv; [exact Hk| exact HK| lia| lia].
Qed.

(** From inflateEnd's return (0xa3ad8): out's check passes; a0 := out; jal free. *)
Lemma gcA_aI : forall (g : G) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z) (c : Cl)
    (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St) (rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (Bud : Prop) (nxt inp outp start skip how eof past rst : Z) (pad0 pad1 : list byte) (Pm : mem -> Prop)
    (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb ->
  rw_cells bsegs m1 (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0x8d050 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gc_atX 0x8d06c 0x58a6c (fun a0 _ _ => a0 = wz outp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of AF.
  intros g O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hhead HPm HB Hat.
  pose proof (gc_RtoP 0x8d050 _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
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
  rw_cells bsegs m1 (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0x8d06c (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gc_atX 0x8d088 0x58a6c (fun a0 _ _ => a0 = wz inp) (wz 2147450880) s2v (addr (g_self g)) O0 O sp gp tp
               lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of AF.
  intros g O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hhead HPm HB Hat.
  pose proof (gc_RtoP 0x8d06c _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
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
  gc_atP 0x8d088 Pa0 (wz 2147450880) s2v (addr (g_self g)) O0
    ((g_self g, GZ_STATE_SIZE) :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g) sp gp tp lo c s m Σ0 Σ st
    rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
    (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) Pm ms ->
  evt bsegs (gc_atX 0x8d0b0 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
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
  GzContracts.cstr bsegs m1 P path -> In (P, P + (zlen path + 1)) K -> keeps bsegs K m1 m2 ->
  GzContracts.cstr bsegs m2 P path.
Proof using Hlv_e Hfk_e lv_of fk_of.
  intros m1 m2 K P path [Hb Hf] Hin Hk. split; [|exact Hf].
  apply (bytes_at_agree bsegs m1 m2 _ _ Hb).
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
     rw_cells bsegs m2 (addr (g_self g)) (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0x8d0b0 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gc_atX 0x8d0cc 0x58a6c (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) s2v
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

Definition gc_s2b (e : Z) : word := wz (if (e + 5) mod 18446744073709551616 =? 0 then -5 else 0).
Lemma gc_s2b_0 : gc_s2b 0 = wz 0. Proof. reflexivity. Qed.
Lemma gc_s2b_m4 : gc_s2b (-4) = wz 0. Proof. reflexivity. Qed.
Lemma gc_s2b_m3 : gc_s2b (-3) = wz 0. Proof. reflexivity. Qed.
Lemma gc_s2b_m5 : gc_s2b (-5) = wz (-5). Proof. reflexivity. Qed.
Lemma gc_s2b_eq : forall e2 : Z,
  wz (Z.land (bv_swrap 32 (Z.b2z (0 <? (e2 + 5) mod 18446744073709551616) + -1) mod 18446744073709551616)
         18446744073709551611) = gc_s2b e2.
Proof.
  intros e2. unfold gc_s2b. pose proof (Z.mod_pos_bound (e2 + 5) 18446744073709551616 ltac:(lia)) as R.
  destruct (Z.ltb_spec 0 ((e2 + 5) mod 18446744073709551616)) as [L|L].
  - replace ((e2 + 5) mod 18446744073709551616 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    apply bv_eq. vm_compute. reflexivity.
  - replace ((e2 + 5) mod 18446744073709551616 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    apply bv_eq. vm_compute. reflexivity.
Qed.

(** From free(path)'s return (0xa3b54): fd's check passes; a0 := fd; jal close. *)
Lemma gcA_aP : forall (g : G) (h e : Z) (O0 O : list (ptr * Z)) (K : list (Z * Z)) (kb : Z) (sp gp tp : word) (lo : Z)
    (c : Cl) (s : St) (m m1 : mem) (Σ0 Σ : rts RT) (st : St)
    (rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (e2 : Z) (Bud : Prop) (nxt inp outp start skip how eof past rst : Z)
    (pad0 pad1 : list byte) (Pm : mem -> Prop) (P : mem -> word -> Prop) ms,
  0 < addr (g_self g) -> addr (g_self g) + 248 < 2 ^ 63 -> In (g_self g, GZ_STATE_SIZE) O ->
  In (addr (g_self g), kb) K -> addr (g_self g) + 136 <= kb -> - 2 ^ 31 <= g_fd g < 2 ^ 31 ->
  rw_cells bsegs m1 (addr (g_self g)) (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0x8d0cc (wz 2147450880) (wz e2) (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gc_atX 0x8d0f8 0xc7168 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) (gc_s2b e2) (addr (g_self g)) O0 O sp gp
               tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of AF.
  intros g h e O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 e2 Bud nxt inp outp
         start skip how eof past rst pad0 pad1 Pm P ms HA0 HA1 Hself HK Hkb Hfd Hhead HPm HB Hat.
  pose proof (gc_RtoP 0x8d0cc _ _ _ _ _ K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 P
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
  zstep.
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep.
  zstep.
  unfold keep in Kh, KI.
  rewrite gc_s2b_eq.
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
  rw_cells bsegs m1 (addr (g_self g)) (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) ->
  (forall m2, keeps bsegs K m1 m2 -> Pm m2) -> Bud ->
  gc_atR 0x8d0f8 (wz 2147450880) s2v (addr (g_self g)) O0 O K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6
    s7 s8 s9 s10 s11 (gc_closeR rr st) ms ->
  evt bsegs (gc_atX 0x8d104 0x58a6c (fun a0 _ _ => a0 = wz (addr (g_self g))) (gc_rcw rr) s2v (addr (g_self g)) O0 O sp
               gp tp lo c s m Σ0 Σ st rao s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud
               (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1) Pm) ms.
Proof using Hlv_e Hfk_e lv_of fk_of.
  intros g h e rr O0 O K kb sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s2v s3 s4 s5 s6 s7 s8 s9 s10 s11 Bud nxt inp
         outp start skip how eof past rst pad0 pad1 Pm ms HK Hkb Hhead HPm HB
         (m2 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F & fc & -> & Hfc & HI & FR &
          Hk & Hr).
  assert (Hhead2 : rw_cells bsegs m2 (addr (g_self g)) (gc_hde g h e nxt inp outp start skip how eof past rst pad0 pad1)).
  { apply (rw_cells_agree bsegs m1 m2 _ _ Hhead). rewrite gc_hde_size. change (Z.of_nat 136) with 136.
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
  gc_atR 0x8d104 (gc_rcw rr) (gc_s2b (g_err g)) (addr (g_self g)) O0 [] K sp gp tp lo c s m m1 Σ0 Σ st rao s0o s1o s2o s3
    s4 s5 s6 s7 s8 s9 s10 s11 P ms ->
  evt bsegs (gc_post Σ rao sp gp tp s0o s1o s2o s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo (Some g) file
               (None, gc_val (g_err g) rr) st) ms.
Proof using Hlv_e Hfk_e lv_of fk_of Hlaws client.
  ltac2:(KReplay.run1z (kr_t_PGzclose_rB ()) [] "#1w@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g007;p,3ptrp,2DSp,2ISO3S10g000dS11g008XS12Q11Q11O2g0097S13g009WS14!sc%!sA$S15O1Q13Q14!sT'S16O1g00:7S17g00:ZS18g001`S19Q!s%1g002jS1:O1O1S1;O1S1<!s2%=O1S1>O1S1?O1S1@Q!s%&1p,2Clp,2StQ1@g00;8S1AQ17Q18Q!sc%O1pB1000S1BQ1Bg00;ZS1Cp,2RTO1Q!s0+!sj'!s%IBQ1@p-0!t$%!s+%g00=5S1Dp,3envfEfDfCfKfIfGfFO7g000JS1EQ1@fHg00><S1FQ1?g00>bO2O3g00@DS1Gg00@`S1H!sL$1BS1IQ1=O!w=%A=S1JQ1?fKO2!s7%gS1KQ1EQ!wl$BAS1L!x93fQO4S1Mg00C]S1NO3Q!sX'Q!s<$E8S1O!s<4FZS1PO3!s9/H=S1QO3O2!tJ&I_Q1I!w~,ES1R!x=2Q!s80R!s+'R!w_+!s$3S1SO1S1T!s8/Ug00KLS1VfP!y^$M0S1WQ!u^6RO4O1p,4addrg00N]S1X!sK9fOg004FS1YQ15O1S1ZfNfMfLfKfJfIfHfGfF!x-&BfAf@f?f>f=f<f;f:f9f8f7f6f5f4OQg00P:S1[!y#$BQ1[!y6'!s/~!s/Gg00PT!{i$!w<%!|`&\O1S1]Q1@O2S1^Q1^!sZ$!|:%!|p$_O1S1`Q1`g00Q@S1a!xo$DfGg00Q[S1bg00S5S1cQ!z{$Q1UO2S1d!s4'HQ!z]%`!y7$TOS1e!t#&fO2S1gO2f_f^!vo%!sZ%!wv&Q!wq6eO4O1O2Q1VfcO1!wF3Q!xs9!s[$fQfPfO!xB05f4f3f2OOf1Q1df0g00TmS1hQ1@O1S1ifAg00UOS1jg00W3S1kO1O7O3Q1ag00XPS1lf0O1!s5%YhS1mf`f^f]f\f[fZfXfbQ1ZfWfVfAO<!sL%[RS1nQ1kfAQ1gg003fS1og00]0S1pg00^MS1qfRO1Q1oQ1pQ1qfS!s3/T!s3/UO1Q1YQ1pO1O3!s$&4!t6%_jS1rQ1kfafYfAO4fHfAf=!}]%!s$%i202fcpB0120O2i211F!s3$1O2i222t6!s4$!sO$32t5!s4$3O2i242t4!s4$4O2i252t3!s4$5O2i262a7!s4$6O2i272a!sl%7O2i282a!sl%8O2i292a!sl%9O2i2:2a!sl%:O2i2;2a2!s4$;O2i2<2a1!s4$<O2i2=2a0!s4$=O2i2>2t!sP%>O2i2?2t!sP%?O2i2@2t!sP%@O2i2A2m!sP%Ag00aKS1sQ1kg00bdS1tfFfD!y2&!~<;!yH%Lg00dRS1uQ10fTO2fSg00e4S1vQ1AQ10O1S1wQ11Q1h!s4&xg00eTS1y!zW7TO4fRO2O4fEOIf6O3f0!#38~!#38SQ!~n,`!s%$!~Y'IQ1bQ1cQ!~D5bO2Q!~7%zO2faf`!~7Jg!~7,e!~7L!s[$fSfR!~;2!~73Q1ifAQ1jQ!}x-Q!}s+Q1mfbf`f_!}r&ZfdQ1ZfYfX!}n&Q!}i+z!}@?!s3'V!s3/W!}Z:Q!}U%cf[!}U$J!}U3!zj$0!s-&1!s-&!s>'3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:O!|f+!s-$<!s-&=O!|T+!s-$?!s-&@O2!zB~!zBK!zKCJ!zK<c!zK+{O2fbfa!zKJh!zK,f!zKLhO4S1|O1fT!zP4!zN7B!zN@c!|I$!zP%[feQ1ZfZfYfB!zN/BQ1{!zAL!s3'X!zNAdf\fBO4fKfB!zN~!zN\Q1sQ1kQ1tfJfH!w,&!#Bv:!wC%PQ!#7S$XO2fWQ1vQ!#7F%xQ!#798XO4fVO2O4fIOIf:!#79$!{c~!{ccL!{c<e!{c+}O2fdfc!{cJj!{c,h!{cL!s[$fVfU!{d2!{`7D!{`@efc!}`$`f_f]fgQ1Zf\f[fD!{`/DQ1}!{F?!s3'Y!s3/Z!{`Aff^fDO4fMfD!{`~!{`V!z:~!z:bM!z:<f!z:+~O2fefdfA!z:Hk!z:,i!z:L!s[$fW!z<4!z:7E!z:@f!|5$!z<%^fhQ1Zf]f\fE!z:/EQ1~!z,L!s3'[!z:Agf_fEO4fNfE!z:~!z:T!#6l+NfL!w#&!#Rl:!w=%T!#6l%\O2f[!#6lE\O4fZO2O4fMOIf>!#6l~!#6lG!{O:O!{O<h!{O'20O2fgfffC!{OHm!{O,k!{OL!s[$fYfX!{S2!{O7G!{O@hff!}L$cfbf`fjQ1Zf_f^fG!{O/GQ20!{5?!s3'\!s3/]!{OAifafGO4fPfG!{O~!{ON!z%~!z%YP!z%<i!z%+1O2fhfgfDf@!z%Fn!z%,l!z%L!s[$fZ!z'4!z%7H!z%@i!{|$!z'%afkQ1Zf`f_fH!z%/HQ2!ytM!s3'^!z%AjfbfHO4fQfH!z%~!z%L!#6J+RfPf[!vy$O!#b@9!w7%X!#6J%`O2f_!#6JE`O4f^O2O4fQOIfB!#6J~!#6J>!{>:R!{><k!{>+2O2fjfifFfB!{>Fp!{>,n!{>LpO4S23O1!#`1%!{E/!{A7J!{A@kfi!}>$ffefcfmQ1ZfbfafJ!{A/JQ22!{#?!s3'_!s3/`!{AAlfdfJO4fSfJ!{A~!{AF!ys~!ysPS!ys<l!ys+4O2fkfjfGfCf?!ysDq!ys,o!ysL!s[$!#f}'!yr,!yp7K!yp@l!{n$!yr%dfnQ1ZfcfbfK!yp/KQ24!ycL!s3'a!ypAmfefKO4fTfK!yp~!ypD!#6'+VfT!#XT%!#`t4!#63$!w1%\!#6'%dO2fc!#6'EdO4fbO2O4fUOIfF!#6'~!#6'5!{,:U!{,<n!{,+5O2fmflfIfEfA!{,Ds!{,,q!{,L!s[$!#d<'!{1,!{,7M!{,@nfl!}&$ifhfffpQ1ZfefdfM!{,/MQ25!zk?!s3'b!s3/c!{,AofgfMO4fVfM!{,~!{,>!y_~!y_GV!y_<o!y_+6O2fnfmfJfFfB!y_Dt!y_,rO1f>!y_HtO4S27O1!#jz,!yd'!yb7N!yb@o!{]$!yd%gfqQ1ZfffefN!yb/NQ26!yUL!s3'd!ybApfhfNO4fWfNf>!yb~!yb:!#5a+ZfX!#WC%!#X94!#5i$!w'%`!#5a%hO2fg!#5a3|ffO2O4fYOIfJ!#5M~!#5M+!zc:X!zc<q!zc+8O2fpfofLfHfD!zcDv!zc,tO1f@!zcH!s[$!#bP'!zd,!z`7P!z`@qfo!|`$lfkfifsQ1ZfhfgfP!z`/PQ28!zF?!s3'e!s3/f!z`ArfjfPO4fYfPf@!z`~!z`4!yN~!yN>Y!yN<r!yN+9O2fqfpfMfIfE!yNDw!yN,uO1fAf=!yNF!s[$!#hz,!yP'!yN7Q!yN@r!{I$!yP%jftQ1ZfifhfQ!yN/QQ29!yAL!s3'g!yNAsfkfQO4fZfQfA!yN~!yN2!#5$+^f\!#MT%[!#Vi5QfP!v}&d!#5$%lO2fk!#CcElO4fjO2O4f]OIfN!#5<~!zc;[!zc<t!zc+:O2fsfrfOfKfG!zcDy!zc,wO1fCf?!zcF!s[$!#`x'!zg,!zc7S!zc@tfr!|`$ofnflfvQ1ZfkfjfS!zc/SQ2:!zI?!s3'h!s3/i!zcAufmfSO4f\fSfC!zc~!zc+!y=~!y=5\!y=<u!y=+;O2ftfsfPfLfH!y=Dz!y=,xO1fDf@f<!y=D!s[$!#g9,!y?'!y=7T!y=@u!{8$!y?%mfwQ1ZflfkfT!y=/TQ2;!y0L!s3'j!y=AvfnfTO4f]fTfD!y=~!y=&!#4r+bf`!#Ek%!#MG4!#4z$!#58$h!#4r%pO2fo!#4r223fnO2O4faOIfR!#4^v!z>:^!z><w!z>+<O2fvfufRfNfJ!z>D|!z>,zO1!#`Y$!z>D|O4S2=O1!#_4'!zE,!zA7V!zA@wfu!|>$rfqfofyQ1ZfnfmfV!zA/VQ2<!z#?!s3'k!s3/l!zAAxfpfVO4f_fVfF!zA~2!y/~!y/+_!y/<x!y/+>O2fwfvfSfOfK!y/D}!y/,{O1!#_m$f;!y/B!s[$!#e<,!y-'!y+7W!y+@x!{&$!y-%pfzQ1ZfofnfW!y+/WQ2>!xwL!s3'm!y+AyfqfWO4f`fWfG!y+}!#4?+ffd!#D|%!#Er4!#4G$!#4]$l!#4?%tO2fs!#4?37frO2O4feOIfV!#4?m!z,:a!z,<z!z,+?O2fyfxfUfQfM!z,Cp+01@!z0,}O1!#^p$f=!z0A!s^+!#]N'!z7,!z37Y!z3@zfx!|0$uftfrf|Q1ZfqfpfY!z3/YQ2?!yq?!s3'n!s3/o!z3A{fsfYO4fbfYfI!z3w!xy~b!xy<{!xy+@O2fzfyfVfRfN!xyGA!xy,~O1!#^2$f>f:!xyCAO4S2AO1!#cN,!x~'!x|7Z!x|@{!z}$!x~%sf}Q1ZfrfqfZ!x|/ZQ2@!xoL!s3'p!x|A|ftfZO4fcfZfJ!x|u!#4%+jfh!#<f%g!#D{5]f\!#4G%p!#4%%xO2fw!#O6ExO4fvO2O4fiOIfZ!#4=d!z9:d!z9<}!z9+BO2f|f{fXfTfP!z9GC!z9+!yg%1!#]c$f@f<!z<C!sa$!#\A'!z=,!z97\!z9@}f{!|?$xfwfup+01@Q1Zftfsf\!z</\Q2B!yz?!s3'q!s3/r!z<A~fvf\O4fef\fL!z<o!xnue!xn<~!xn+CO2f}f|fYfUfQ!xnGD!xn0BO1!#]'$!#:%%!xn@!sa$!#b3,!xp'!xn7]!xn@~!zr$!xp%v!zF$Q1Zfuftf]!xn/]Q2C!xaL!s3's!xn@!z'$fwf]O4fff]fM!xqm!#4#+nfl!#6V%!#=L4!#4/$!#4E$t!#4#%|O2f{!#A&3=fzO2O4fmOIf^!#3k[!yr:g!yr;!~t%!yu'DO2!vP%~f[fWfS!yxGF!yx0DO1!#\@$!#H/%!yx@!sa$!#Zv'!y|,!yx7_!yx?!u<$f~!|%${fzfxp+01CQ1Z!w^$_!y{/_Q2D!ya?!s3't!s3/u!y{DBfyf_O4fhf_fO!y{g!xilh!xi?B!xi+E!xi%A!xn%\fXfT!xlGG!xl0EO1!#[o$!#9X'!xl>!sa$!#`f,!xn'!xl7`!xlCB!zv'!xq%y!zJ$Q1Zfxfwf`!xo/`Q2E!xbL!s3'v!xoDCfzf`O4fif`fP!xoe!#3d+rfp!#6;%!#714!#3l$!#4&$x!#3d$!x3$!}}&!#3j3Af~O2O4fqOIfb!#3jR!yv:j!yv?D!yv+F!tb%C!|;%^fZfV!yvGI!yv0GO1!#[O$!#Gh'!yv>IO4S2GO1!#Z,'!y},!yy7b!yyCD!y~+A!z',{p+01FQ1Z!wh$b!z#/bQ2F!ye?!s3'w!s3/x!z#DEf|fbO4fkfbfR!z#_!xgck!xg?E!xg+H!xg%!v\$Cf_f[fW!xgGJ!xg0HO1!#[/$!#9O+!xg=!sa$!#_m,!xf'!xd7c!xdCEp!zt+!xi0|p+01GQ1Z!}S$c!xg/cQ2H!xZL!s3'y!xgDFf}fcO4flfcfS!xg]!#3`+vft!{/,s!#705ifh!#4%%|!#3c+!#8w%D!#MPD!sT%4!v_$O2O4fuOIff!#3}I!z3:m!z3?G!z3+I!ts%F!tQ$faf]fY!z3GL!z30JO1!#[5$!#GX+!z3=!sa$!#Ye'!vl,!z37e!z3CGp!z8'!|E%p!z=+f~p+01IQ1Zf}f|fe!z6/eQ2I!yt?!s3'z!s3/{!z6DHp!y;$eO4fnfefU!z9W!x\Zn!x\?H!x\+J!x\%!vT$Ffbf^fZ!x\GM!x\0KO1!#Zp$!#9T+!x\=MO4S2KO1!#_H,!xa'6!x_6f!x_C!w&$F!xd;@p+01JQ1Z!}`$f!xb/fQ2J!xUL!s3'|!xbDIp!z'$fO4fofffV!xbU!#3m+!#H]%!uJ-!|56nfmflp!#4<&!tL$!#3y+!~+&H!#@^3!x`$GO2O4fyOIfj!#3b@!y{:p!y{?J!y{+L!tS%!v8$Hfdf`f\!y{GO!y{0MO1!#ZZ$!#GK+!y{=!sa$!#Y/'!vP,8!yx6h!yxCJp!y}'!|5%p!z&0!y}$LQ1Zp!#;&+h!y~/hQ2L!yd?!s3'}!s3/~!y~DKp+01CfhO4fqfhfX!y~O!xTQq!xT?K!xT+M!xT%!vL$Ifefaf]!xTGP!xT0NO1!#Z@$!#91+!xT=!sa$!#^_,!xV'9f5!xT4i!xTC!vn$!za%p!xY5!}4$M!xT&!#9F%i!xT/iQ2M!xGL!s3&p+01@!xWDLp+01DfiO4frfifY!xWM!#3O+!#BS%!uP-!vU6rfqfpp!#6B4E!#3U+!xR&L!#3U3!v\$KO2O4f}OIfn!#3U7!yv:s!yv?M!yv+N!tJ&!t8$fgfcf_!yvGR!yv0PO1!#Z>$!#G8+!yv=!%IU$}!#_i,!vK%;f7!yv4k!yvCMp!y{'!|0%p!wV0!y{$O!yv&!#Ig%k!yv/kQ2N!y\B!s6-A!s62B!y|DNp!y+$kO4ftfkf[!y|G!xLHt!xL?N!xL+O!xL%!vD$Lfhfdf`!xLGS!xL0QO1!#Yv$!#8t+!xL=!sa$!#^8,!xN'<f8f4!xL2l!xLC!v]$!zY%p!xQ5Fp+01P!xL&!#91$fl!xL/lQ2O!x?U!s6-C!xODOp+01GflO4fuflf\!xOE!#3E'p!~m'Ap!u\5@!va6u!#M5$!#6G1I!#3N+Q!x\%P!#LxHQ!#Lx$OO2!s/%BOIfr!#3h-!z9:v!z9?P!z9+P!t[%!v?$Nfjfffb!z9GU!z90SO1!#Z9$!#G-+!z9=UO4S2QO1p!#X`0!vc,>f:f6!zB2n!zBCPp!zG'!|T%p!wn0!wS$R!zB&!#8R%n!zB/nQ2P!yzE!s6-D!s62E!zBDQp+01IfnO4fwfnf^!zB?!xG?w!xG?Q!xG+R!y|&p+01Ofkfgfc!xGGV!xG0TO1!#Yq$!#9&+!xG=!sa$p!#^'5!xI'!#lG$3!xG0o!xGC!vU$!z]%p!xL5Ip+01S!xG&!}%%fo!xG/oQ2R!x7U!s6-F!xGDRp+01JfoO4fxfof_!xG=!#3[/!#;A+!wj%p!uY'!#Tj2p!|25p!{I5M!#3g+U!xi%T!#@73!vj$S!#3P&FOIfv!#3P$!y~7y!y~?S!y~+S!t;%!u{$Qfmfife!y~GX!y~0VO1!#Yd$!#F|+!y~=X!y~'!vGA!#zI$5!z+0q!z+C!#6q$p!w[5!#@P+U!z+&!#Ib%q!z+/qQ2S!ydE!s6-G!s62H!z+DTp+01LfqO4fzfqfa!z+7!x<6z!x<?T!x<+T!x<%!#D0$fnfjff!x<GY!x<0WO1!#YD$!#8_+!x<=YO4S2U!x?%!#]Q7p!xD-!#l'%OOf2!xB+r!xBC!vP$!z^%p!xG5!|U$V!xB&!|]%fr!xB/rQ2T!x2U!s6-I!xBDUp+01MfrO4f{frfb!xB5!#3@/!#5P+!uQ$!ws%p!#TV>!vm9p!v+5Q!#3L+Y!xy%X!#3L3!t|$W!#3L&JOIfz!#3L$!z,-|!z,?V!z,+V!t2%!sx$Tfpflfh!z,G[!z,0YO1!#YN$!#F{+!z,=[!#3C&!vEJ!#z/%OOf4!z0+t!z0C!#<&$p!wb0!z:,!w/$X!z0&!#Ij%t!z0/tQ2V!yhE!s6-J!s62K!z0DWp+01OftO4f}ftfd!z0/!x4,}!x4?W!x4+W!x4%!ul$Ufqfmfi!x4G\!x40ZO1!#Y-$!#8S+!x4=\!x4'!{XM!#kP%OOf5Q1df1Q1ifu!x761!x7/!vE$!z\%p!x<5!|E$Y!x7&!#8t$fu!x7/uQ2W!x#U!s6-L!x7DXp+01PfuO4f~fufe!x5/!#39,!ty$M!sW+!uN$!w=$!#Nu;!vsF!v22U!#3B+]!y$%\!#LQH]!#3P$[!#3Y&NOIf~!#3Y$EQ!tH%@!zH?Y!zH&!#4_%p+01Wfsfofk!zEG^!zE0\O1!#YU$!#Ft+!zE=^!zE'!vZL!#y~&OOf7Q1df3Q1ifw!zE/g00g8S2XQ1D!uj?Z!}4+!#7N%Y!ur$ftfpfl!umG_!um0]O1!#Vv$!#6D+!um=_!um'!yNL!#i'&OOf8Q1df4Q1ifx!um,!uc$!}5$5!}5/[!uO,p!zt0!}I$!yR%!}5&!#EV%y!}5/y!vP0[!vP&!|o0M!}#2N!s62O!s62P!}GD\p+01Tfy!#z_%fyfi!}H'S2Z!}M2!u9$Q!s]+!uf$!uE$!#ET6!}aK!vJ2Y!}M,a!yA%`!}MIaO4S2!ta$_!}P'ROIS2\f1O3!&0w$i2B2mspB012B!x/&4!x//Zp!x&:!#Br+\!x/&!#;f$fx!x//xQ2Y!#5f4!x,S!wu@!uV$Sfx!#YS%fxfh!#;P1!zR%2Z!x#&2\!}M?\!#49/!x>%fvfrfn!}JGa!}J0_O1!#Z/$!#Gq+Q1WQ2[!}3%!y&L!#z7&OOf:Q1df6Q1ifz!#3z-f0Q1lf7!x$/^p!zS5!}@,!tn$`!x$&!#CD%|!x$/|!v40^!}17P!wr2Q!s62R!s62S!x:D_p+01Wf|!#R=%f|fl!x80m!sK+]p!uT:!ze$a!uO&!#@_%}!uO/}!uO0_!uO7!u?H!s6-T!uOD`p+01Xf}!uO%Gf}fm!#=z5!#@;+!sV$!u_$!x5$!#E`;!#3gE!vC2]!#3S+e!{J%d!#3SHeO4S2!w=$c!#3S&VOI!|Y?`!|Y0!uD%fzfvfr!|YGe!|Y0cO1!#R'$!|[,!|Y$]!|Y%!v0L!#cd&OOf>Q1df:Q1if~!|Y3!y~$ap!wJ0!z02!z'$cQ!#5w2@!z%-p!$$[$!v0-b!z+7T!yd2U!s62V!s62W!z+Dc!tt+A!#OI%!s2$fp!|Y-!to'B!to0c!to7!t_H!s6-X!toDdp!vj'B!to%!wh$Bfq!{y4!w2,!sZ$!uP$bp!#:2>!|5F!|l2a!{y,i!zj%h!{yIiO4S2!si$g!{y'Z!{yAd!{y0!uD%f~fzfv!{yGi!{y0gO1fr!{{1!{y$^!{y%!v0L!#[$&OOfBQ1df>Q1ip+01C!{|3!yI'D!uI0e!yI7!y%8!s6-Y!s62Z!yIDgp!wz'!$>X%!u3$Eft!{8+!sP'hp!xQ'F!#q0%!s2$!%,q$!yq-!#9>+h!t/+fp!#;{>!z,F!zd2e!yq,m!xb%l!yqImO4S2!tp$k!yq'^!yqAh!yq0!uD,Cf~fz!ytGm!yt0kO1!#A,$!yv,!yt$_!yt%!v3L!#ax&OOfFQ1dfB!yt&G!yt3!x,'jp!v['H!#F1%p+01IfxO2f9!#7A%!sO$!sm$!x%2ep!wE'm!#7A%!sp$ap+01!%b~$!&P`$!sa+!sE$KQ1Z!vp6!%_'+`!vs%!ti$iO7!sm$5frame!tR1b!tW+K!sg$g00gVS2a!sY$g00i<S2b!u^&K!zu$g00jXS2cp,2R!vY$!u3$KO3!sB%l3S2d!sW'!tL$Q2`!|$$g00mMS2eQ15Q15g003OS2fQ16!yv$1Q1!&N},mnS2g!xa%Q11f0O3O1g00nKS2h!s=14S2ig00nhS2j!ta+dO2S2kO3i2C2pnpB012CQ1Z!tr&10GS2lQ16p,7cl_liv!v3%O1Q!sj-cO2S2m!#ZB$2l!&Wy$g010`S2nO2S2op,9cl_!vr$s!sf&g011?S2p!sk1q!tF'2`S2rg013:S2sQ16Q2mO2g013ZS2tQ!s9$!ta4O2!s?$5Q1ZO2S2uO!#^l,3Q2oO1S2vQ2qQ!tD-dO2!#\J%!&Uq$141S2w!tc/Q!s5-!sT'g015OS2x!|x'!}0%2kQ2!{$$nQ1ZO6g0176S2y!xb%1O2!s$7!#4c/dp!y}'!sm$lp!{t'!{I$!#:w1!#GK;!}o2!|X2j!#4c'2!#3T$21!#4cG22O4S2zp+020!#4c&c!#4c@m!#4c/!uD,Hp!#Vx&@!#4iE22!#4i-20O1f{fw!#\/$!$6%&WQ2z!#4i$!v9L!#\/&OOfKQ1dfG!#4i%L!#4i0!#3X+!~~$!wh$M!#3X8n!ue6!#3U3!#5\+!s5$!tA$Np+01oQ!#3P%Q!#3K'N!z}%!#3F,f!s=%!|w%!#3A&!se$l!tY0!%^P&!#<U$!#3N&Q!#3I$2i!}r/gO2S2{O3!~X1Q!~S6k!~S1fO2S2|!sT+!~C5!sV$p!sV1}!sV&r!}y%Q2|O2Q!~/9k!~/%!}|/2vQ2}!sz/!u3$~!}w-!}c/f!}r1gO2S30!tN&!}p3{Q2|!{r&ZO6Q!}k%N!}k=!xB0!{@,!wf$!xL$O!zj$!xB5O!xB4!}L$O!xB2Op!#;+$!xB,!#y/$!xBIhO2S31!xBGlO1Q2{!x3>!sG$~!w|3{!w|<l!w|9~!w|/h!#6r/Q30!wm/!sC+!wj331Q2{!~n$!wj/O!wj9!#6U/h!wa'21!vg$p+01op!}9'!#C[1!#6iJ!#7H1n!#6U+6!#6U$5!#6UH6O4S3!sW$4!#6U&g!#6U?!$3G$!#3n&!uD-Lp!#6Z'!#6UF6!#6U/!#gY%@!#6Z0Q1WQ32!sA%!v<L!#kc&OOfOQ1dfK!#6X%P!#6X2!|P,np!vp'!wr$!vu$Q!xZ%!|P4R!|P4!}#$R!|P2R!}7%!vW/3!|PMkO2S33!|PGo!#5l0jO2S34!|_>o!#5l0!sV$5!|n234!|n<o!|n835!sz/!u3$6!#5l9j!#5l0!sR$7!}$:3Q34!{1&!}$,R!}$;!wj-S!wj4!s=&!wj1!zF$1!wj04!wjMlO2S38!wjF20O1Q33!w[=!sG%6!wL33!wL;20!wL96!wL/l!#5<17!w=/l!#5<;8Q33!}U$!w:/S!w:7!#5:/!|A$j!ws$!ve$!{V$p!#M_>!#5ND!#6,122!#5:+:!#4'$9!#5:H:O4S39p+028!#5:&k!#5:@5!#5:/!uD,Pp!#5?'!#5:F:!#5:/8!$9N,!#5?/Q1WQ39!sD%!v?L!#y|&OOfSQ1dfO!#5=%T!#RZ1!{{+U!{{4np+01V!{{2!#75$!v+07!{{MoO2S3:!{{G3!#4g0nO2S3;!|2>3!#4g0!sV$<!|A3;!|A<3!|A9<!sz/!u3$=!#4g9n!#4g0!sR$>!|S::Q3;!z^&!|S,V!|S9!wX0op+01W!wX2W!zP$!wX08!wXL20O2S3?!wXG4O1Q3:!wI>!sG$=!w:3:!w:<4!w:9=!w:-20!#4U1>!w'-!sC,!w$4?Q3:!|p$!w$/W!w$5!#4S-!#3Q$n!w_$!vc$p+027p!#B'4!#Z%$p!#4gG!#5F126!#4S+>!#3D$=!#4SH>O4S3@p+02<!#4S&o!#4S@9!#4S/!uD,!y`$!#4X$!#4SF>!#4S/<!$5P,!#4X2Q1WQ3@!sG%!vBL!$/V&OOfWQ1dfS!#4V%X!#4V2!{l+2!#a;$!{l2Z!u[$!uw0;!{lM3O2S3A!{lG7!#4F/22O2S3B!{{>7!#4F/!sV%C!|23B!|2<7!|29C!sz/!u3$D!#4F822!#4F/!sR%E!|D:AQ3Bp!zQ%!|D,Z!|D7!w?-[p!#4x$!w?-<!w?M4O2S3F!w?G8O1Q3A!w0>!sG$D!vy3A!vy<8!vy9D!vy/4!#4,1E!vj/4!#4,;FQ3Ap+02>!vg/[!vg3!#4'/4!ws$!wD$!va$p+02;p!#O{4!#KR+!#4?D!#4v12:!#4'+B!~t%A!#4'HBO4S3Gp+02@!#4'%23!#4'@=!#4'/!uD+!#]y$!#40$!#4'FB!#4'/!#3b%!#PX,p!#40-Q1WQ3G!sJ%!vEL!#`4&OOf[Q1dfW!#4-%\!#4-2!{V']!uB$!uc0>!{VM7O2S3H!{VG;!#3o06O2S3I!{e>;!#3o0!sV$J!{t3I!{t<;!{t9J!sz/!u3$K!#3o96!#3o0!sR$L!|-:HQ3Ip!z=%!|-,^!|-5!vkB8O2S3M!vkG<O1Q3H!v\>!sG$K!vM3H!vM<<!vM9K!vM/8!#3C1L!v>/8!#3C;MQ3Hp+02B!v;/_!v;1!#3A/!~?$6!vn$p+02@p+02!#Km$p!#?b/!#jm$p!#3UG!#442>!#3A+!%FS$2E!#3AHFO4S3Np+02D!#3A&7!#3A@A!#3A/!uD+!#Zb$!#3F$!#3AF!%TQ/2D!~u%!#N_,p!#3F1Q1WQ3N!sM$!vHM!#\x&OOf_Q1df[!#3D%`!#3D2!{,?:O2S3O!{,G?O1Q3O!{,>?!~c1!t$$P!{<3O!{<<?!{<9P!sz/;O2S3Q!~c::!~c1!sR$R!{N9!uw-!sM$SQ3Op!yn%!{],b!{]3!v58@O1Q3S!v5>!sG$Q!u~3S!u~<@!u~9Q!u~/<!~<2R!uo/<!~<;!ul-<O2Q3!zi%!ui/c!ui/!~F0!}D$:!vB$p+02Dp+02Cp!#=}4!~i$!~ZJ!#392B!~F,!%?G$2I!~FIJO4S3!uN$H!~F';!~FAE!~F0!uD+!#Wk$!~K%!~FG!%MJ/2H!~F%Tp!~K?!~I$T!~I%!vKL!#Z+&OOfcQ1df_!~I&d!~I3!z^5B!#=a0=!y3+!zj7C!}y1>O2S3U!zy2!ss-!sF$V!{0<C!{09U!t1/?O2S3W!~0:>!~01!sR$X!{BD!sM$YQ3!wZ$I!{E/f!{E1!u{:DO1Q!ta'!}g,Y!u]<D!u]9W!u]/@!}g2X!uN/@!}gF@O2Q3Yp+02J!uH/g!uH,!}e0!|c$>!uw$p+02Hp+02Gp!#<I4!~0$!}yK!~X2F!}e,!%6c$2M!}eINO4S3Zp+02L!}e'?!}eAI!}e0!uD+!#Tz$!}j%!}eGN!}e0L!}e%X!}jC!}h$Z!}h%!vNL!#W>&OOfgQ1dfc!}h&h!}h5!z@5F!}=1A!y6+!}:6BO2S3[!z[<G!z[8!t'-BO2!s5/CO2S3\!}F:B!}F1!sR$]!zyD!sM$^Q3[p!y9%!z|,j!z|/!|{/^!uF<H!|{9\!u:/D!|{2]!u'/D!|{FDO2Q3^p+02N!t}/k!t}'!|y0!{w$B!uR$p+02Lp+02Kp!#:|4!}D$!}5K!}l2J!|y,!%-\$2Q!|yIRO4S3_p+02P!|y'C!|yAM!|y0!uD+!#Qm$!|~%!|yG!%Av/2P!|y%\!|~F!||$!$Ac$!vQM!#T4&OOfkQ1dfg!||&l!||3!|O6E!x@$!z+9J!|LCF!|L1GO2S3`!|L:F!|L1!sR$a!zJD!sM$b!s8/F!xp+!zY,n!zY,!{z+`!th/H!{z2a!tY/H!{zFHO2Q3bp+02R!tG/o!tG%!{x0!zv$F!tr$p+02Pp+02!#H,$p!#97/!|C$!|4K!|k2N!{x,!$|9$2U!{xIVO4S3cp+02T!{x'G!{xAQ!{x0!uD+!#NI$!{}%!{xG!%8n/2!#D0$!#EF-!{}<!{x$c!{x%!vQO!#Pk&OOfoQ1dfk!{{%20!$J`2!{;3I!{;1J!yQ1!yN-J!{81KO2S3d!y`D!sM$e!s8/J!x0+!yo+22!yo'!zq+d!t:/L!zqFLO2Q3!}~$V!t$/!#vm$!zo/!ym$J!tQ$p+02!sc$!wz$!#7,1!{:$!{'K!{b2R!zo,Z!ue%Y!zoIZO4S3fp+02X!zo'K!zoAU!zo0!uD,0!zt,!zoGZ!zo0X!zo%d!ztF!zo$f!zo%!vQO!#M<,OOfsQ1dfo!zr&4!zr5!zI1M!zI1N!y5FOO2S3g!s8/N!w_+!yD,6!uz%!sp@PO2Q3gp+02Z!sa/7O!%@F/!x{%N!t0$p+02Xp+02Wp!#524!zH$!z9K!zp2V!y},^!uD%]!y}I^O4S3hp+02\!y}'O!y}A!%#c/!uD-!sb$!z&%!y}G!%#l/2\!y}%h!z&F!y}$h!y}%!vQO!#IT0OOfwQ1dfs!z$&8!#>q2!xe=RO2!s5/!%QT$2\!xq/:O1g018bS3i!$Yy$2\p+02Zp!xs5!#8e$p+02^!$Yy$!x?%Rp+02;O<S3jfjO2g01:BS3kQ3jO1Q3i!$b<'2<!wc0]!wc&!$ad-2!$}j12!$t712!$qv12R!$b<6S3lfgO2Q3kQ3lO1!+':,!yn8cO4S3mQ!+'{03mQ!+'v03mQ!+'q,3mQ!+'l&!|O0!vA,_!vF$!u_$!vH1!#6t1!||$!|mA[p!wW0\!|O,d!x?%c!|OIdO4S3np+02b!|O'U!|OA_!|O0!uD,:p!#I}&2!|OGd!|O0b!#t2,jp!$%0&bp!$E%&!$x-+R!|O$n!|O%!vQO!$Ru$Jp!$|V&BOOf}Q1dfy!|R&>!|R/p!#pz$!xG%n!xw%2X!vl$N!s+$!xO-!{t$!u=$ap+02`p!xY'!#5<1!xYP!vr$!},$!xY$^!xO,fO2S3op+02e!xR2f!xo'!x7%W!x7Aa!x7+S3pp!u/0<p!#Kp&4!x:Gf!x:%S3q!x=&dO!#aB+!#EG,p!#5p5Q1Wf0!sU%!v>O!#EF3OOp!#NG$df{!x?&@!x?/i2D1zpB012DQ!+<?&!x4~!x4;!x#9Q1Nf0!w}8!w`?!w5$!v['!w2JQ1N!w3~!w3'p!#4/$1!|A$!$`b%g01;\S3rO2S3s!s<$!wC-Zp!wH'cp+02bp!wM'!#9[+!wMU!#6m1`!|Q,hO2S3!tG$!'8J/g01<:S3u!$fw$<ZS3vQ3rQ1eQ1\O1S3wO2Q3wQ3rn010!s#$20000S3xO4S3yp+02YOIS3!%T'>2c!},-{p!uc0>p!#6F'!},G!'|o%S3|Q3sp!#cv%!#6BB!#3&$!vfO!$qI$!#6<,!xl%BQ1df}!xl&!'}>/i2E1b!|y$E!xo%g01=7S3}Q3sg01>[S3~Q18!+@+,:!+?['40g01?CS41Q40Q1I!sB$g01?fS42!s9-O2O3S43O2S44O2!ye$EQ1@f0!z'+@YS45g01A6S46!x5$!s`'S47O1S48O2S49!#y;%ES4:!zl/Q45Q46!w|%Q3sO2S4;g01AS!x=$!sp,<O2!s/%=Q4:g005@S4>!yd$!sJ'!#?N&!s6%Q4<O3S4?dS4@Q4?g01B9S4A!sH/11!uB%!tW04;f0!t9%Q!u&+D!#:0%3r!sZ8f!vK/!tr$B!sb/4>Q1@Q49O2Q!uQ$BUS4CQ3rg01D@!s-%E_S4DQ2rp,5lv_ofg01FFS4EO1!s8-GiS4F!u_%Gg01ILS4G!sE'Q4E!xD%HQ!s;/F!s;%IO2S4Jg01IlS4KQ2nQ11Q2rQ4G!sq%JQS4L!sq0Q4H!u-$1Q4HO2!sw0Q4I!sA'IO2O<p,5Hlv_eO4S4MQ4JQ!u@'fk!st'!s3,!u6'!tt%!sH,O1S4N!s;0!u1&OO2S4PQ!u+4Q!u#$!sg,Q4N!td'N!u#$!sm,Q4O!sA'O!u#'fk!u#%QQ4Pg01K3S4R!vU4SQ1GQ3r!u^$S4TQ!sI$!tm1U!sI'!tv$VQ!sl/!uM&W!sI'HO2S4X!sl0!sI&Y!sI'NO2S4Zg01KXS4[!+KB&!+FX$4\!s6$>O1S4]O2g01L@S4^!s^$\O2S4_!sl']O2Q!s?$g01L\S4`Q4\!s<$S4aO2S4b!+P;%4c!s/%!s^'!sl$dg01M9S4eg01MUS4f!sc%!%Eq$0000i2F2Ha!{B$FQ4dQ4e!sf'aO2!+P;'12Ff1Q4>g01N9g01N_!t1'O2Q4_eO1S4gQ4cQ1Yg01O@S4hO1Q13Q4!$z@$OlS4iQ11!s3$PJS4j!s3+hS4kg01QLS4l!s;'R7S4mg01RVS4nQ4ng01S6S4og01SVS4pQ!sQ&Q4mQ!sG$Q!sB$T:S4q!#9{$TeS4!~=$3rO2S4sg01UHS4tQ4sO4g01UoS4uO7Q!sr9Q!sm$Q!s]$VOS4vg01W6S4w!s<$!s~$!v}%xQ1?O3O4Q4uO7O7g01WY!sw,oO2S4yg01X;f0f2Q4>Q3ug01XmS4z!#58$!s6$YMf0f!vh$zO3dg01Z9!u1%f1O3O4S4{i2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$IQ1a!x4&3rO2Q4bO2f0i2J7__arith!sL$Ji2K7__sat13!s7$Ki2L!s7&2!s7$L!s='M5cstr!s;%Mi2N!s5$1!s5$Ni2O!s5$0!s5$Oi2P4cstr!s4$Pi2Q6!}T$!sD%Qi2R6Hlv!s6'!&S#$6Q4<f0O6i2S1H!s>$S!#7<%4=Q49O3eQ3}Q3s!#7=+g01ZXS4|!s;0O6g01\<S4}g01\dS4~!#;~$]PS50Q40Q1?Q43O3S51O3S52g01^;S53Q3sQ40!sA$O6S54!tJ&52Q49Q1@eO3S55g01_aS56Q1kQ3z!#E;&!#?n=!#?CO!sQ&!#?D{Q41Q1!+XK$R!+X1,!+X:79!sJ-!sG+\O1S57O1O1S58O!+XR259!s95:Q42Q1_Q5:O2O3S5;g01aFQ4~!tZ$]Q1IQ57O1S5<!sO$!s7%9!#@/$!sI,1RQ1;O1S5=O1!sN-8!sN'3O4S5>!sP$!sM$?Q1bg01b2S5@!x3$!s+?g01b_!+SU$5!&FM$@!vh%2Q5AO4!s8,^O2S5B!s;126O2!ss'!sc,2P!sc&S5C!sS/bO2S5D!tQ1!s\-T!s\+E!tD,nO2S5F!sT6L!sT&O4O4S5G!s?%Q1dO2S5H!uc7!uS-V!t8+!&08$@!#C'$5J!t66N!sR+K!uB/>O2S5L!uB<R!s\+M!tE,fO2S5N!t^6!t2,OO4S5PO4O4Q1i!x#=!sb-Z!sb+Q!uB'|!w[8O!sO+R!u?/a!sS,!sY4S!sY+S!t?,jO2S5T!tX6!uj,U!w[%V!t_'{O2S5W!u?95J!s[&!'|{$!#E'$S5Y!t]6M!t/+Z!u8/:O2S5[!u;<Q!s\+\!tz,!zI$]!u;6J!sT+^O4S5_!yw%!#3[%F!#I6&!#37-TO1S5`!~T+2S5a!#LH6Q4>Q1AQ1`O1S5b!t?$`Q5;O2S5c!#;L$5bg01cLS5dQ1k!{0$Q5cO3dS5e!#;{'dNS5!y]$g!#;~'dnS5hQ5;O1Q5f!sU$i!t:'4g01enS5j!+l@$5kO1S5lQ1uQ5kQ1vQ!s?$Q5>Q5?O4O2S5m!tX&lg01fZS5n!s~&m!s~$og01gKS5pQ1@!#3@$hmS5q!%hK%!zk<!w^91GO!#3h2_O2S5r!s;127O2Q5\!s8/cO2S5s!x^<U!x0+t!t%,oO2S5uQ5Z!zX%vQ!#3&CW!sm+w!zb$!|C0?O2S5x!s\'!|'-gO2S5y!su6!}4,zO4S5{!tV%|!~DK[!se+}!s;%!#U9F!%O&%S5~O2Q5CO4Q!#6|+!#6a,kO2S60!tC6!~]+61!t}$62!tJ/!#W>/!%P{+S63O2S64!uA1!~;&f0O2S65Q!#6J0;O2S66!sQ'!#6/,cO2S67!th6K!th+8O4S69!tm%:!}_%CQ5af~!}8&!%Ph-2i2T1tpB012T!#@h$f0O5!#Vd'j5S6;Q49Q3~Q40Q!#VC+R!s%C!#W$%S6!+uL$6=!#>D/6>O1S6?Q!#W%$6?O2O3S6@O2S6A!#V|8kYS6BQ1_Q1HQ48Q1e!#Cc&2S6CO2S6D!#Vw'6!#Xt$1!sN$!#Tv0!si'f0!sh/O2S6FQ!sh+!#Ty&6DO2S6G!#WZ%49O2S6HQ4CQ48g01l@S6IQ47!#E8$!t48Q6H!t51!t2$eQ50!sF$?g01m_S6Jg01nGS6Kg01o3S6LQ49O1Q!#Er%_Q6@O3S6MO3O3S6Ng01o[S6OQ49Q6@O2O6S6P!tM&6NQ6DQ1@eS6QO3S6RQ!#Eo$!#aJ$[p!#oD&dp!#aO/!#t+1!#aOO!#dx+^p+02!%Zk+2iO2S6!#_>$Q!#`Z$ZOI!zw'!~D-62Q!|%55Y!{w%66Q!{1%!{-?!#FD6!#FM-!#FD19!s>96>!z_/!+w_,!s9'U!s95V!#FK%6V!{$%Wg021?!#E}%!#F@-!sc$!#F@+!sA0T!sA&!xV%XQ5?!#92,!vGC!#4+$!zi%!vR;!#=;2RQ!#=3/6Z!~y7Q4>Q!#=''6WO2S6[!#='&Q!#<~$5aO2Q6[O3dS6\Q!#<n&Q5hQ6W!#<i'6]!sp$!#<Q3!u_$O4O2S6^!#<Q&Q5n!sa%6^!sa$_Q!#<G&Q!#<B[H!#<B3`O2S6`!#<B18O2Q5M!s8/dO2S6a!s~;2!#GW'6b!s;,0O2S6c!wM$O4S6d!#<BDX!sm+eQ5JQ!#J<0@O2S6f!s\'!#:>,hO2S6g!su6!#K,'6hO4S6i!tV%j!#<BJ\!se+k!yp&!#<BE!+_a%S6l!#?~&!#?q+!#?V,lO2S6m!tC6!#LS'6n!t}%o!tJ/!#<B/e!#<B,pO2S6q!uA1XQ65!#?~1<O2S6r!sG'!#?~,!xN$s!t^6!#M]&S6tO4S6u!tc%v!|\%DQ6Zp!#qb$!|@$!+aM-!&>j$T!#7,$!#<6-21kS6wQ6DQ3sO2Q!#:?%!uW-6CQ4;!uM%x!sE93rO2S6y!sd,1Q6C!#:}1!#?1$z!#:h-6G!#8i&D!#9s%6yg023LS6{Q6CO1O6Q6xg023mS6|Q3rQ6C!#:n$!wB0!#3g%}!tt&g025YS6~!u-+6Q4}g027CS70!u]&3S71g027oS72!up'O6S7!$'d$@Q71Q6QO3S74!#:C/!$/?+ep!#:H/!$/N6!#:HJ!#yw1!}g%0p!zz$2S75p+02i!#:C%[!#:C'!|E/6oQ!z&6Y!z&%6rQ!y<%O4S76!y<@!#Yg<R!#:I9!#Yj1!s>'5=O1S77!#:',7!#Yv47!#Yv47!#Yv&7!#Yv$7;g029RQ70!#:9579!#:T;78!#Z1277O1S7!sI'7<O2O3O4S7=!#:o%!v8'!#PA5!uN%S!ty02S7>!|w:!#:9/7;O2S7?!#:916ZO2Q7?O3dS7@!#:9/7!#O|+7A!#:98!u%$O4O2S7B!#:9-!sa$7B!sa$C!#:9eI!#:93aO2S7D!#:919O2Q5S!s8/eO2S7E!s~;2!#Nf'7F!s;,!vp$G!zo$O4S7H!#:9DY!sm+IQ5J!#Q$1AO2S7!#[c'!#85,iO2S7K!su6!#Vs'7LO4S7M!tV%N!#:9J]!se+O!s;%!#:9F!+k`%S7P!#=u&!#=h'!#=M,1mO2S7Q!tC6!#S?'7!vU&S!tJ/!#:9/f!#:9+7TO2S7U!uA1!#:9$!#=u/=O2S7V!sG'!#=u,!xN$W!t^6!#[5'7XO4S7Y!tc%ZO4S7[p+01EQ!|C%A!|C&E!#:<571!#:<%g02:>S7\Q!#5W0gp!$06/!$?K6!#7A1!#72Y[p!#77&Dp!#7<$!sy$!v9$!$0e$Q6lQ3sQ6!sF$!$0_A!#jI$!$[Y=p!$0P'f8f7g02;lS7]!#;e'g02<GS7^Q3xO1S7_!$Qc%aQ1Gg02=fQ!#v^$1IQ6=O1S7`O2S7aO1S7bQ3x!#w1%xQ7a!xq%cQ1ag02>CS7dQ1kp,2St!z`4!zz%p,3zrd!s+$ip,5d_tinp,6d_toutp,5i!s7&i!s7&7dblocksp,7i!s0'6rd_eofp!x6$1x!v}+DOCS7e!u=$!$L]$w!yc$0p!|'$2S7f!s6%f0O2S7gO3S7h!sN$1g02?lS7i!u'3f1O4g02AIS7jO3S7k!s}'xQ1xO!&?~%S7l!&@/&U1gpB112US7m!$FM%D!}J%nO2S7oO2!#@|/3xO2S7!#6Y$!w`&f0!#U1'7q!#TJ%7pO2Q7_g02BgS7r!w{$O6Q7]Q7cQ7oQ!$$1%QQ4PQ4SQ4TQ4UQ4VQ4WQ4XQ4YQ4ZQ4[Q4\Q!x7%sQ!#|F'7`!#|F&!x;$S7t!uJ'u!s/'v!#{W%!#{|$7`!#{|+!#{v$S7w!#{y/7!#{y1S7xQ4gQ7uQ1YQ!#{X-Q!#{S%Q!#{N%Q4k!#y}8!#z<=g02DCQ11Q!#z4%xQ18!zr$O3S7yO2S7zQ!#{6%Q!#{1FQ4vQ7y!#zi'Q4yQ4{!#yf$!#yZ$!#yQ/7b!#yQ$7tO2f!#ws$J!#x|$!#y0-!#y#$!#xv$!#xm$!#xe$!#x[$!#xQ$S7{Q7ce!xB$eQ7nQ7]!vp$ag02Df!zU3Q1xO4S7|g02FLS7}!}#:!|6&!|1'O7S7~O2g02H2S80!t:$|Q7~!|<-xQ!{}$81Q4A!{N'w!,A-$p-0f0g02HNS82Q4ei2V1on10112V0002!$:2%i2W1e!y/$WQ80!|~&1O2f0O6S83Q8!tN$kS8!#yX$1Q!}'62O4Q!|~$85!w/$!,RH'2IJS86!sV43O4S87g02Jf!$_\-!s9$LAS88!s<-g02M\!sh99Q3rO3S8:g02O;S8;!sX+OTS8<!s[9=!s[&>O1S8?O!$gw+!$Ne&89!#^U'3Q1KQ8:!s?-!#}L%3O!$`E-g02Q1!t6,g02RMS8@!tN7O3!tM$!vD2SjS8A!t}9B!sV&!tP%B!tP/Q1aQ!uj-UFS8Cg02VcS8D!tJ81!sr$O!#NT$1Q1Hg02X=Q!sT64O4S8EO1Q8CQ8EO1!zC$YZQ4\Q!vv64O4O2!#6[&!uQ&8>!u&'=g02Z7!uT9F!u>'1a!#5'%8F!#56$8F!#:q+19Q!#f#$!wt-GQ3rg02[T!t#9G!xC2!$R,4!sN%H!$Tc18H!$Tc18H!$Tc-8HQ1QO3S8I!tY,!u`$g02\o!t',O2S8Jg02^LS8K!~e-!y'64O4O3g02_f!se/!vl/8?Q1[!s>$!sk%1EQ8JQ!s~C5!s~&aC!s;-0O3O3i2X1i!~P$X!#8G&!#4f$b`!vC7Q1!%Cl$!$?Q$!wA&f0!wm$!$>s%!#M;$>O1O1S8L!wn%i2Y1!,R%$Yg02dB!t%%g02e_!z[82!{|4g;!wz9M!}V/!w]%M!{@%!wV%I!}O+Q!|d64O4!|S,!sM'6!sM888O3!v@,!td&hX!vC8!tN%!s$?!sn%f0O!$3W$Si2Z2E'!v@$Zi2[2g!s2%[Q7|eS8NQ10Q81Q83Q82Q84Q85!#A~/_Q8G!sz5!st%!sn'~eO4O4Q7]Q!#@k-Q10Q7hQ7kQ4>!#9%$O2i2\3_H!#>^$\S8Oi2]2_H!s5$]!st%f!#qi$8!$$y%!w#%@Q6DQ7^Q2h!$M'%3yO3S8Q!vy%!#Ev%Q7bQ8Q!~4&Q!#EY%Q1aQ!#EQ~!#EQ82g!tv0R!#E_-!t{$!v8'1EQ1wQ8R!#Dc,!#AX,U!#DX-!s$%eg02j6S8S!#Ku1!t+%Q6DO6efwp+02IOhOBi2^3sfE!w{$^OB!s-1Q1WQ3rO1g02kaS8TO6!$R[/Yp!#LW&!$7%+`p!$RV\Kp!$RV/\p!yt$!#HV'gO2S8!s|$f!$W,/3u!vg$vQ1NQ!'2w$QQ1N!$RI0!$WH$X!$\G@b!#QQ+8!$YG1=p!%%>&5!#SVF!,WV%S8W!$9P%1p!%J1&ip!%ca&ap!&#Z&Yp!&nU$!$X4+!vQO!&Ha$Mp!&XY&E!$:$$AQ1df|!#R?%!,X-/e!x4~!x4;!x#71yQ1Ng02mP!#7z$f0O3S8!$vv'!wt0!wW?8WQ1VQ8XO1S8!uD$!w4~!w4Vi2_1vpB012_!&|m$!$\M/!#{@+S8Z!s<$!$\M~!$\M7!$\@5!td+4S8!#{V$OIS8!&gy,!$BY@!$ZK$!$BXG!#3i%p!$Z{~O7!#Rx&!w@&!$`W-!uLMQ8Zp!$]D~!$]DP!uG1}Q8ZQ!$\A7!$[X&!$,dF!s%~!s%B!$#<-!s${S8]!s1,^!#BZ'2S8_O1S8`O2S8a!#Y:'8b!$_>;8ZO2S8cQ!$_+'8dQ8bQ4@Q4?Q!$^SE8c!$^S'!t?+!$^S%g02moS8e!}7'Q4aO2!sl,4B!sX/!#[&$8aO2Q8cg02nOS8f!}q+1!$O?'!#Bq$!si&8d!si$e!yJ&!u|+Q4|!s60O6Q4}Q4~Q8ZQ51O3S8gQ53!y}$!$Nk'8h!s{'gQ8a!$Nk%8i!#tX%8\!|es!$Nf~1kO1Q5;!$?z$!#ne3G!#lv3!$I6&!x{%j!$,&$5LQ!$Gj3VQ!$EW2!$,e&8aO2S8kQ5ZO4Q5[Q!$Cz0!$CS95eQ5iQ5o!#pgB!$?O4wQ8j!#w0$5xQ!$>F%8lQ1iQ!$:^D!z0$T!xV%!#}I+Q6;Q8aQ!$9C7!$7E+8`!$9>/8mO2S8n!|w,o!#}?%8`!{O,6FQ!sI+!{O+nO2S8p!};'!v[$qQ4CQ8`Q6IQ8!%ip$!$8r98q!$8r18n!$8r-Q6JQ6KQ6LQ8aO1Q!$8U%8rQ6O!uX$!$8P$8s!{V'rQ8nQ1@eS8tO3S8u!$8P~!$8P9!$8C&!#=7$!$8C+!xA%!s2%!$4z78k!$8CN6WQ!$6'1!t/D!{D&!wu$v!t::!$5d96\Q6]Q!$4@C!$2Q46e!{D$CO4Q6fQ!$1H%8w!{D$!$,jM!xG$!{G/wQ8n!$,e$!zf&!#u',8m!$,e&8x!sE93rO2S8y!sd,1Q8m!{L-z!{L/8p!yt'n!z\&8yQ6{Q8mO1O6Q8xQ!$,Q$8m!$,Q6!w5%z!t`&Q6~!tm+6Q4}Q70!u?&3S8{Q72!uM'O6S8|!tF'{Q!{5%}!$,B~!$,B9!#Qe&!{5%[OIS8~!z/'w!$,8A8v!$,8490!xb@Q7;Q!$&R'!sR'!$&%<7@Q7AQ!$$]C!#~n47I!zV$\O4Q7JQ!#}e%91Q1iQ7ZO4S92p!#z/I8{!zY'!#z&,!vL%!#z&~!#z&U8ZQ8np!#z&sQ!#y}'8nQ7^!#@w+S93O3S94!#[0/!#8<'Q4!sQ+!#ym&95Q!#vP,!#N6%!t$&!#vE+!#9m&ZO2Q93Q7r!t@/6O6S9!ta$!ss$!#vHG7sQ7vQ7wQ!#u-~Q!#tf%!$|K$!#Pk'98!#tvG98!#tvJ95!#tf`Q95eS99Q!#`W2!xJ%!#`W'8[O3S9:O1S9;O3S9<!xS09:!xN%9:!xI+=!#``~!#``E!u#%>p!#``@9>!#~E-9?!#`cAQ!#`^,!#5w%!sI$Q8n!#`^0!#`O0!#`W2Q8TO6Q93Q96!#`Z~!#`Z;!#[L5g0308O4S9!~K$!#[:N93p!#_@~!#_@~!#_@~!#_@,31VQ!#_@+9A!#_@Y9AO1S9Bp!w4~!w4Y!#_;+i2`1sn200112`01021112D!s'$!%Iw9eO4S9C!${=$a1E!sq$a!#`-$!%LU'n!%Lf2n!%Lf/n!%Lf,!sI'9C!sZ29C!sZ/9C!sZ&!%Ba~!%BaQ!v=8fO4S9Dp!%G};!%B~Cp!%G5SQ9D!%C%~!%C%%!%\}'9D!wp%!#Hd$1O!s+$!#eR~!#eRL!%L?%f!w@'Y!w@0!#YC@!w@%!%`^%!#eXI!%Gr&!#c6~!#c6$!%KJ9!w2~!w2DQ1O!%KJ+!w0Q!vV'!#i_J1O!w-~!w-+!~C%1!#ia5!#O5~!#O5:!#wP8e!%+^$9EQ!%J{;9FO4S9Gp!#Os%9H!w_,6pp!u/0!$FI3p!%c_0p!#4%:!|v%!u_O!#Ks3!wU%D!#Lw$!#VY7!#Jl&54Q55!#S_%9H!uAs!sQ&!uB~!#dL6!$ZZC5!$ZZ4!t2%5a!vN:!#cg>!$N<&!sc%!#S3>!$vb+6PQ!$qW1!~m$[p+02fp!{l0!#S>6!voK!#Ci1cQ7!t'$jQ!{%%\!#`,'!$T9-7SQ!$Qv45Y!#]]$7VQ!$Q0$!vQ%!ul<!#`05!t2D6!t2;!#X|$!vx6!#`$J!s+6^Q5]!$Yb$5[Q5E!$TI-fO2S9I!sU1!$YX,!$k|'9J!s;,2O!%#9$O4S9K!#i[3QQ5J!$mx1BO2S9!%5G&6bQ5TQ5UO4S9!#Z'%!$XjB!%91/!$+,Fl!$+,%9O!$\A&!$\4'7FQ5FQ5I!tH%P!$X5;g!$,b+9QO2S9R!td1!$X5$\!#n1%!s:%tQ5NQ5OO4S9S!t-%T!xE%F!xE&!'Jt%2F!|?6!$jk+73Q!$gS1^p!#9,&gp!|D0!#hH$p!|DX!#>$1d!$1_+lO2S9!sc$k!|L&]!|L+!ws/9PQ!v56Y!v5+!u|%O4S9V!u|@!#aA0!sR&!#_v$!vP6!#aAJ!s+568Q67!ya%66Q5t!zb/gO2S9!#s,1!{o-!$aZ'9X!s;,3!$rf%O4S9Y!{o4}!{o$!$cV/CO2S9Z!sG&7FQ60Q61O4S9[!sk%\!{oCr!{oR!'S3%O2!~U%!~H+9JQ5uQ5w!tE%]!{l<!'T\+O2S9^!t^1!{i%M!#t}%!w$%bQ5yQ5zO4S9_!t'%`O4S9ap+01G!xB&C!xB&G!{l6!$`C'Q7\Q!zB1!sZ$!#E&+!#Mp+!{f,!|+2!{uZ]p!{z'Fp!|#%dp!%~~&!#EY$Q9O!$`>+!#ESA!#e:%!{<$!#Dy2!{H$p!#ED'f:f9!#e:+!$AG$9FO1S9b!$A<19!$LJ%9F!#_]'c!#_]~!#_]:k!$V_%!vQ$FOCS9d!#_R%1!$_j0mO2S9e!$Va$9fQ!$^u&!$^p%9g!#_Y%F!#7]$hO2S9i!$^p19FO2S9jQ!$^Z'9jO2Q9bQ7r!vD$!$^U$9cQ9iQ7{Q9!$YI$9dQ9h!$YI'Q7|Q!$Y&I]O7S9kO2Q!$X}'9kQ!$GsCa!$GsD9k!$Gs'!un/Q10Q9fQ8O!sM$!$GR&;!|S%lO!$GR>9GO3S9m!$GR39m!y<&m!$GR~!$GRAk!#ep+!tv%n!yG/!yD&9f!#ep,n!$GR@F!#em1!#:H1!sI$!$GM%!sV$K!#em@9EO1S9og0325S9p!#em1!$#0~!$#04!#Nj8O!$G<A!'l;/6!%uZ$p!tv'?p!&@3&7Q5~!#Kk%3p!&^&&kp!&uu&cp!'8_&[p+01W!#S6-!uTO!'e+$Op!'aA&G!#LC$CQ1d!$-X7!#f21!w7~!w7B1yQ1OQ!$F=+!vuO!$F5$!vu~!vuV!#es+!#W3+!$Ex-8~!#U#J!#TT$!#RcG9op!#U#~!#U#0!$D:5!uJL!$:S%!#WK~!#WKW8hQ!$<n+~!uAs!#WK~!#WK<!$+mDk!#WKn!$'X&!#WKD!$;T+8sQ!$8R1!#WK~!#WK4!#yJ$!#WK+!$,w$!#JG%!#V?68k!#WKc!t2Ev!#WKz!#V678j!#Jl$9LQ!#Up&qQ1iQ!#SLN!$8M+8|Q!$5]1!#SL~!#SL+!#?u&!x@%]OIS9!%B4&!uE%!s2&!#SB68v!#SB5sp!#SBL!sR&!#SBc!#R,78j!#R,$9ZQ!#Qg&t!wf$`O4S9up!#OII!$5]/!vL1!#OI~!#OIU!$5]'!#OIt!$5B$95Q9iO2Q!$46'9iQ99Q!#Ie+!$0<$!$/y~!$/y<kQ!$/k$!#Hy4!$/T7!#He:!{n&!sI$!$/T%!#HeC9oQ9p!$/O9!#DO~!#DO4!$/<$!#D9N!$/<$!#H0~!#H0~!#H0~!#H0%!$/,+!vuP!|S$!#H0~!#H0^!$-xOgO4S9v!$Zv$!$-s49D!$--/D!$--'!sG+v!sG0v!sG$!#}d~!#}dQ!uj8hO4S9wp!$&3~!$&32Q9w!#~+~!#~+%!$-M+w!w]%!$-M%!$oy$!#~4~!#~4K!$-M&h!w@'[!}-0!#Jz@!w@%!&a-%!#K%G!$-M+!#MI~!#MI'DS9x!$-S8!w8~!w8DQ1P!$-S+!w6Q!v\'!w3JQ1P!w4~!w4/!~L%!$-V<!#H-~!#H-4!$-V;!%vS&S9y!$-[=zO4S9{p!#Hq&!+xV,9!tK$!u4,!#lf3p!&af'p!#47?!}+%!udO!#Dq3!w]%F!w]&!#IG5S9}!$-^8|!uDs!sQ&!uE~!#V96!#yeC5!#ye4!t2%!#Rf$!#Lr6!#V9>!#tW%!sc%!#L4>!$-^>!~x$]p+02hp!{t0!#L?6!voK!#C31eQ9!x>$lQ!{+%^!#V9+!#y<,9]Q!#w\45Y!#w\'9!$no,!ul<!#V96!t2C6!t2;!#Q}$!vx6!$-^\6tQ6s!#}m%rQ6b!#|`-hO2S9~!s[1!#}m,!&:`':0!s;,4!%^B%O4S:1!$hu3kQ5J!$/k1DO2S:!&:i&9JQ6mQ6nO4S:3!sk%!&<?B!%vc/!#}mF!/=K%S:5O2!$$V$!$$I'9XQ6cQ6e!tH%6!#}p;i!#}p-:7!ta1!#}p$S!$kQ$!s:%7FQ6gQ6hO4S:8!t'%9!xB%H!xB&D!xB&H!|<6!$-[>`p!#92&!se$!|A,!$Lo1!|AP!#>01f!#z$+nO2S::p+02m!|I&_!|I+!wp/:6Q!v56Y!v5+!u|%O4S:;!u|@!#Z?/!sR'!#Xt$!vP6!$-[\7XQ7W!y^%7VQ7F!z_/iO!&BG<!&8,&!s8,5!$5K%O4S:<!$j,3O!{f$!$/b/EO2S:=!sG&9XQ7QQ7RO4S:>!sk%?!{fB!%l8/!{fGo!$-U'!~L$!~?+:0Q7GQ7!$7C$:@!{c<j!{c0A!t^1!{c%E!$l^$!uJ&JQ7KQ7LO4S:B!t'%C!{c%I!x9&E!x9&I!{c6!$-R/!z91kp!#E%/!#Mu+!{],!{{2!{lZ_p!{q'Hp!{v%!s=$Dp!#EX'Q:5!$-R+!#ERA!#^/%Xp!$lk=!#EC%f<f;!$-R3zO1S:D!$$<2z!$$<%z!$-R&:E!#^6~!#^6:m!$+/%!vQ$HOCS:F!$-R8oO2!$-O$:G!$-O2:H!#^T%H!#7N$IO2S:J!$-O2zO2S:K!$-O+:KO2Q:DQ7r!vA$!$-O$:EQ:JQ7{Q:Ee!s6$FQ:I!$-OV_O7S:L!$-O-:L!$-ODc!$-OD:L!$-O'!un/Q10Q:G!$-O2=!|M%MO!$-O?{O3S:N!$-O3:N!y9%:N!$-O~!$-OAm!$-O,!tv$O!yD/!yA&:G!$-O+:O!$-O@H!#dh1!#:<1!sI$!$-O%!s8$M!$-OAyO1S:Pg033eS:Q!#dm1!#u,~!#u,4!#Nc8P!$-OA\!#S6-7!tI$!tv,Ap!$iZ'Q7P!#K\%5p!$iRD!#S2-!uTO!+l_$Qp!$iR'!#L4$E!#L4%!#yV6!#eH1!w:~!w:B1yQ1P!$-R,!vxO!$-R$!vx~!vxY!#eK+Q!$-U79r!#TyJ!#TN$!#RZG:!u&$!#Ty~!$-U?!uJM!$+:%!#WE~!#WEN!%=z':R!$-X/9r!uDs!#WE~!#WE=!#}hCk!#WEo!#|S%!#WED!$-X>!#WE~!#WE4!#xN$^OIS:S!vH't!#V<A8k!#WHd!t2Dv!#WHz!#V378j!#Jr$:2Q!#Um&TQ1iQ!#SLN!$-[>!#SL~!#SL+!#@%&!xC%_OIS:!$2T&!uE%!s2&!#SB68v!#SB5Vp!#SBL!sR&!#SBc!#R378j!#R3$:=Q!#Qm&W!wf$!#OOM!$-X/!vI1!#OO~!#OOU!$-X'!#OOt!$-X':JO2S:X!$-[+:JQ99Q:MO4S:Y!$-^~!$-^Hm!$-^%!#I04!$-^7!#Ht'S:Z!#Hw1!{t&!sL$!$-a%!#HwC:PQ:Q!$-a9!#D^~!#D^4!$-a$\OIS:[!#DKK!$-d$!#HE~!#HE~!#HE~!#HE+!$-g+!#HEN!$-g$!#HE~!#HEa!$-jOiO4S:\!$-j2!$%g'Q!$%g+QQ!#}^~!#}^\Q!#}^~!#}^/Q!#}^~!#}^;!#\z$3wO2S:]Q!#}i~!#}iX3w!#}\<:^O4S:!#FN$OIS:`Q!#{U9:`!#{Us:]p!#{U~!#{UW!s+%!#lK%Q:!&Ty':a!#{nq!tP&!#xT?:a!$r>-!$r,%:b!#IAA!#|Q~!#|Q[!yy%!#|QJ!w4&!#|Q~!v{$!#|Qu!#uW@!x@&!#I;/S:c!#xUV2!%e3&6D!zf%1!'#q335US:dQ8eQ6C!&cM3!s%~!s%c8LO1!s$~!s$8S:eO2!%}y,9Q!%{1,:!%,]$:g!#\P/1!vx&!%yV0!#8\$:df0Q!s]'hQ!s`+!%q?&:gO2Q6}Q8f!&oB&!sd1Q6}!se&!sb$e!%hN%!xZ%3S:iQ!&nj$:]!%qf,:iQ:g!%y9$!#R8~!#R8A!~I%!#~QJ!}=&!#R51p!#R2K!t2J!#7v%g!%3T&!t:4!#Rr]!#}4-:@Q!#{T1!~Q&!#{T%!#{C&j!#RrL!xD$!#Rr2!w'%!#{C~!#{CX:!t4$!#RrB:]p!#{CW:gQ7^Q:^O1S:k!#u02^!#u0%^!#{C'lQ!#y$3:^O2S:mQ!#6'&!vy%!~4&g0362S:nQ17!#H4$7!-1Z'EQ17f2O1f1f0!$O`'1Jf3f2O2!s/%1O2O3S:o!#RX$!sI,2f1!sI%2f!,%:%!ss$3O1!sA$!%cG&:pQ:o!sB&4O1!t$$!sB&g036Pf2!tJ%f0n20!#CK&12!s-%0i2b2b!yH%bi2c2b!0vg$ci2d1!,Y@$dS:qQ!uR4:ppB112b!s+$c!s+$dS:rf0!vK$gQ:mQ!'bH$:fO!'h^'J!sC%!uL$!s1$mO2O3dO4!#zy$Q:kQ7r!wm$!#|o%lQ:J!%lM~!%lM]!#I,$!&b@H:!&b@Uw!&ey%w!zT&!%l`a:leQ!#~92!{|%!#~9':_O3S:t!#~94t!|/&t!#~9~!#~9L!tv%up!#~9Au!#~9X!#9|%!sI$Q:g!#~9J3wO1S:vg0374S:w!#~9~!#~9YQ!#~9~!#~9@Q!#\r~!#\r~!#\r\Q!#~9~!#~9+Q!#~9~!#~9~!#~9Gvp!#~9~!#~96:]Q!#{v~!#{v$!#Wf~!#Wf<!#{v?:a!#{vq!t7&tQ1iQ!#VxN!#|+8!#z^I!u<&!#z^~!t2$!#z^u!#z1%!#U$M!&;58!#U$7Q!#T{$8mQ:eO2!#Pm'x!#QL48m!#QL1:hQ!sN+!#Q:'xO2Q8zQ8f!&:~&1!#Q:08z!#Q:'x!#Q:+!tl%3S:y!&:b%!#Q:0yQ:x!#Q:/!#z~I!wW&!#OobT!#OoHx!#Oow!#{6$!#OBNyQ:x!#{6~!#{6n:xp!#OB~xQ93O3Q:X!#:60!sC&!&8b,:qQ!#Kh'xQ8Z!#Kh%8^!#Kh2!{F$c!#K`-!#xz&!#|+&!tI,;O3Q!#z5@:x!#z5HvQ:w!#z53!#xg|!#Bs~!#Bs~!#Bs_!#xg~!#xg'Q!#xg~!#xgN!#xM2!#UW'!sM$000!s'$!sF$S!sF]i2e3KFR!{,$ei2f2KI!s2$fi2g4Hec!#4b$gi2h4_H1!su%hf1f0O2!sw-1!'2j&!t=%i2i3_H9!s3$i!sSEj3_H8!s3$j!sSEk3_H!1QD$k!sSEl3_H!va%l!sS+1!sS;m3_H!1R&$m!sSEn3_H!1RI$n!sSEo3_H!#4v$o!sSEp3_H!w<%p!sSEq3_H!#[;$q!sSC!s+$\!sLH]!sL?!$W-'\!sR2!wL<r2FR!s2$r!sR'1!sR<s2HI!s2$s!usEt3H!1X:%t!uMD+01A!|^+S!tV+!sU%0!u|80!sL%i2u1x!t$+!sQ$12u!sQ11!tN2!sL92!sLH3!sLH4!sLH5!sLH6!sLH7!sLH8!sLH9!sLH:!sLH;!sLH<!sLH=!sLH>!sLH?!sLH@!sLHA!sLCi2v4Herr!s4$vi2w3Hlo!s3$wi2x3Htp!s3$xi2y5Henv!s]%y!s+$Bi2z1P!s1$zi2{3s1!#3X${i2|3s!#8B%|i2}2s!#7y$}i2~2s!#7X$~i302s7pB0130i312s!|q$31i322s5!s2$2i332s4!s2$3i342s3!s2$4i353s2!tv$35i363s1!s3%6i373s0!s3%7i383ra!s3%8i392st!s2$9i3:2Σ!s2$:i3;3Σ!t{$3;i3<2m!u<$3<i3=1m!s1$=!u$$`!s+$Yi3>2!vA%3>i3?2!v@%3?i3@2g!s2%@i3A2s!s2%Ai3B1K!s1$Bi3C2O!t8%Ci3D2!w=%3Di3E4file!s4$!&FX$Uo").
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
  ASTA RT Σ (WalkB.pin PMc mo0)
    (gc_atX 0x8d0b0 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0) (wz 2147450880)
       (wz (g_err g)) (addr (g_self g)) (owned (Some g))
       ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
       sp gp tp lo c s m Σ0 Σ st ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       (rt_credit RT Σ0 <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0))%nat)
       (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
       (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g)))) cf ->
  implMA bsegs node nstep obsF (gc_tail g) st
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
  change (implMA bsegs node nstep obsF
            (gbind gops (gfree gops (Some (fst (g_path g)))) (fun _ =>
             gbind gops (c_close gops (g_fd g)) (fun rr =>
             gbind gops (gfree gops (Some (g_self g))) (fun _ =>
             gret gops (None, gc_val (g_err g) rr))))) st1
            (gc_Q g file Σ0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf1).
  rewrite (gbind_mbind _ _ (gfree gops (Some (fst (g_path g))))).
  (* to free(path)'s entry *)
  apply (implMA_evt_eq RT AF nstep Hnobs _ _ _ Σ1 (fun _ => True) (cfg_model cf1) _
           (gc_atX 0x8d0cc 0x58a6c (fun a0 _ _ => a0 = wz (addr (fst (g_path g)))) (wz 2147450880) (wz (g_err g))
              (addr (g_self g)) (owned (Some g))
              [(g_self g, GZ_STATE_SIZE); (fst (g_path g), zlen (snd (g_path g)) + 1)]
              sp gp tp lo c s m Σ0 Σ1 st1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ1
               /\ (length (rt_live RT Σ1) <= length (rt_live RT Σ0) + lv_of FGz_error)%nat)
              (gc_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf1 mat_stable_true (asta_pin RT Σ1 _ _ cf1 HAs1)).
  { intros ms [Hpost Haft].
    eapply (gcA_aE g h' e').
    7: exact (gc_after 0x8d0b0 _ _ _ _ _ _ [] _ sp gp tp lo c s st st1 m m1 Σ0 Σ Σ1 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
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
           (gc_atX 0x8d0f8 0xc7168 (fun a0 _ _ => a0 = wz (g_fd g)) (wz 2147450880) (gc_s2b (g_err g))
              (addr (g_self g)) (owned (Some g)) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ2
               /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ0) + lv_of FGz_error)%nat)
              (gc_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HA3)).
  { intros ms [Hpost Haft].
    eapply (gcA_aP g h' e' _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    10: exact (gc_after 0x8d0cc _ _ _ _ _ _ [] _ sp gp tp lo c s st1 st2 m m2 Σ0 Σ1 Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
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
           (gc_atX 0x8d104 0x58a6c (fun a0 _ _ => a0 = wz (addr (g_self g))) (gc_rcw rr) (gc_s2b (g_err g))
              (addr (g_self g)) (owned (Some g)) [(g_self g, GZ_STATE_SIZE)]
              sp gp tp lo c s m Σ0 Σ3 st3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ0 - cr_of FGz_error <= rt_credit RT Σ3
               /\ (length (rt_live RT Σ3) <= length (rt_live RT Σ0) + lv_of FGz_error)%nat)
              (gc_hde g h' e' nxt inp outp start skip how eof past rst pad0 pad1) (fun _ => True))
           cf3 mat_stable_true (asta_pin RT Σ3 _ _ cf3 HA5)).
  { intros ms [Hpost Haft].
    eapply (gcA_aC g h' e' rr _ _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    6: exact (gc_after 0x8d0f8 _ _ _ _ _ _ ERRNO_IV _ sp gp tp lo c s st2 st3 m m3 Σ0 Σ2 Σ3 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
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
             (gc_after 0x8d104 _ _ _ _ _ _ [] _ sp gp tp lo c s st3 st4 m m4 Σ0 Σ3 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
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
  GzContracts.cstr bsegs m (addr (fst (g_path g))) (snd (g_path g)) ->
  env_A Σ c s m (owned (Some g)) sp tp lo -> rd_eof s (g_fd g) -> errno_cellA m ->
  rw_cells bsegs m (addr (g_self g)) (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk_of FGzclose_r <= FRAMES_MAX)%nat -> cr_of FGzclose_r <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzclose_r) <= LIVE_MAX ->
  ASTA RT Σ (WalkB.pin PMc (cfg_model cf))
    (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc 0x8cfd4 m)) cf ->
  implMA bsegs node nstep obsF (gzclose_r gops (Some g)) s
    (gc_Q g (addr (g_self g)) Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo) cf.
Proof using Hcl_errno Hclkeep HCLOSE HERR Hfree Hlv_e Hcr_e Hfk_e Hnobs AF Hrd_frame Halign Hlaws client Hstk_rt Hstk_c Hstk_e Hstk_f Hcpc_c Hcpc_f Hpc_e cstack_of cpc_of pc_of gbind_mbind gret_mret.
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
           (gc_atX 0x8d0b0 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
              (wz 2147450880) (wz (g_err g)) (addr (g_self g)) (owned (Some g))
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
              sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ <= rt_credit RT Σ /\ (length (rt_live RT Σ) <= length (rt_live RT Σ))%nat)
              (head_cells addr g nxt inp outp start skip how eof past rst pad0 pad1)
              (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))))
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
             (keeps bsegs (fp_of addr (owned (Some g))) m) _ ms2 EO); [intros _; split; lia| |exact H2].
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
  GzContracts.cstr bsegs m (addr (fst (g_path g))) (snd (g_path g)) ->
  rw_cells bsegs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  zri m (addr (g_self g) + GZ_OFF_STRM) i ->
  env_A Σ c s m (owned (Some g)) sp tp lo -> rd_eof s (g_fd g) -> errno_cellA m ->
  rw_cells bsegs m (addr (g_self g))
    (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1) ->
  lo <= bv_unsigned sp - stack_of FGzclose_r -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  fdfs_only PMc -> mat_stable PMc -> ART RT Σ m -> call_ok RT Σ m sp lo -> bv_unsigned sp <= rt_ceil RT Σ ->
  (length (rt_frames RT Σ) + fk_of FGzclose_r <= FRAMES_MAX)%nat -> cr_of FGzclose_r <= rt_credit RT Σ ->
  Z.of_nat (length (rt_live RT Σ)) + Z.of_nat (lv_of FGzclose_r) <= LIVE_MAX ->
  ASTA RT Σ (WalkB.pin PMc (cfg_model cf))
    (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (addr (g_self g))) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6 F fc 0x8cfd4 m)) cf ->
  implMA bsegs node nstep obsF (gzclose_r gops (Some g)) s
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
           (gc_atX 0x8d050 0x95608 (fun a0 _ _ => a0 = wz (addr (g_self g) + 136)) (wz 2147450880) s2 (addr (g_self g))
              (owned (Some g)) (owned (Some g)) sp gp tp lo c s m Σ Σ s ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 True
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (keeps bsegs (fp_of addr (owned (Some g))) m)) cf Hms HT).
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
  assert (ZS1 : rw_cells bsegs m1 (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)).
  { apply (rw_cells_agree bsegs m m1 _ _ Hzs). rewrite zs_head_size.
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
           (gc_atX 0x8d06c 0x58a6c (fun a0 _ _ => a0 = wz (addr po)) (wz 2147450880) s2 (addr (g_self g))
              (owned (Some g))
              ((g_self g, GZ_STATE_SIZE) :: (pi, zlen (b_data (g_in g))) :: (po, zlen (b_data (g_out g)))
               :: (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ Σ2 st2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ <= rt_credit RT Σ2 /\ (length (rt_live RT Σ2) <= length (rt_live RT Σ))%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf2 mat_stable_true (asta_pin RT Σ2 _ _ cf2 HT2)).
  { intros ms [Hpost Haft].
    eapply (gcA_aI g (owned (Some g)) _ _ (addr (g_self g) + GZ_OFF_STRM)).
    9: exact (gc_after 0x8d050 _ _ _ _ _ _ [] _ sp gp tp lo c s s st2 m m1 Σ Σ Σ2 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                (fun (rc0 : Z) (_ : St) (m' : mem) (a0' : word) =>
                   a0' = gzw rc0
                   /\ rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2)
                   /\ (exists j, rw_cells bsegs m' (addr (g_self g) + GZ_OFF_STRM + ZSTREAM_PUB) [CB 64 j]))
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
           (gc_atX 0x8d088 0x58a6c (fun a0 _ _ => a0 = wz (addr pi)) (wz 2147450880) s2 (addr (g_self g))
              (owned (Some g))
              ([(g_self g, GZ_STATE_SIZE); (pi, zlen (b_data (g_in g)))]
               ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g)
              sp gp tp lo c s m Σ Σ4 st4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ <= rt_credit RT Σ4 /\ (length (rt_live RT Σ4) <= length (rt_live RT Σ))%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m2 => GzContracts.cstr bsegs m2 (addr (fst (g_path g))) (snd (g_path g))))
           cf4 mat_stable_true (asta_pin RT Σ4 _ _ cf4 HT4)).
  { intros ms [Hpost Haft].
    eapply (gcA_aO g (owned (Some g)) _ _ (addr (g_self g) + GZ_STATE_SIZE)).
    9: exact (gc_after 0x8d06c _ _ _ _ _ _ [] _ sp gp tp lo c s st2 st4 m m3 Σ Σ2 Σ4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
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
           (gc_atX 0x8d0b0 0x88d4c (fun a0 a1 a2 => a0 = wz (addr (g_self g)) /\ a1 = wz 0 /\ a2 = wz 0)
              (wz 2147450880) (wz (g_err g)) (addr (g_self g)) (owned (Some g))
              ((g_self g, GZ_STATE_SIZE) :: msg_allocs g ++ [(fst (g_path g), zlen (snd (g_path g)) + 1)])
              sp gp tp lo c s m Σ Σ6 st6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              (rt_credit RT Σ <= rt_credit RT Σ6 /\ (length (rt_live RT Σ6) <= length (rt_live RT Σ))%nat)
              (head_cells addr g nxt (addr pi) (addr po) start skip how eof past rst pad0 pad1)
              (fun m1 => GzContracts.cstr bsegs m1 (addr (fst (g_path g))) (snd (g_path g))))
           cf6 mat_stable_true (asta_pin RT Σ6 _ _ cf6 HT6)).
  { intros ms [Hpost Haft].
    eapply (gcA_w10 g (owned (Some g)) sp gp tp lo c s m Σ Σ6 st6 ra s0 s1 s2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ nxt
              (addr pi) (addr po) start skip how eof past rst pad0 pad1 _ _ ms HA0 HA1 ltac:(lia)).
    eapply (gc_RtoP 0x8d088 _ _ _ _ _ _ (addr (g_self g) + GZ_STATE_SIZE) sp gp tp lo c s m m5 Σ Σ6 st6 ra s0 s1 s2 s3 s4
              s5 s6 s7 s8 s9 s10 s11 _ _ _ _ ms).
    6: exact (gc_after 0x8d088 _ _ _ _ _ _ [] _ sp gp tp lo c s st4 st6 m m5 Σ Σ4 Σ6 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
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
                  implMA bsegs node nstep obsF (gret gops (f, Z_STREAM_ERROR)) s QQ cf).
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
  assert (Hcs : GzContracts.cstr bsegs m (addr (fst (g_path g))) (snd (g_path g))) by exact (conj (proj1 Hpm) Hpc8).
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
