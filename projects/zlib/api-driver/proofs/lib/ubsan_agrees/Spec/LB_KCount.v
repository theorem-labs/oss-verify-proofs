(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import PropExec MState ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad MSafe STree Malloc Prog KInv KStep KLink KEv Relim StepB Gap NFKern LB_Kernel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import OldShims.                   
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_LB_KCount () := KReplay.lz_vm "#$52I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec4KInv4mled00I47Corelib7Numbers7BinNums1Z00I4ELinuxProcessSemantics?!s<25State5Model00C!tgV3Lib5ITree4resp!te,4Init9Datatypes4list!tgTevent00I!tgZ6Decode7brk_ans!soY!wA$5KLink2KL!vDY!sj$9LB_KCount2LNC56Stdlib6ZArith6BinInt1Z2le!sB<3add!tMaernel2BB!sl\6Malloc4PGSZ!tv=powK!z_?2!sD=8positive!sKI3!sKG1!zU25Logic2or!|V/!s@/ex!s@:3and!s[<q!yw^!~:$9brk_phase!y}^!sp$6ld_brkK!t]k2!yGc;round_up_pg!yN=mul!u%l4!#4:;6option!x64!#4\,prod!wJc9!wJ%regK!tXC1K!tXA1!#7A[Nodes5nstepK!sj`4node08C!#71adec_brk!vx\5KStep@!yj$_ceiling_lt!#6M=t!u%[8OldShims=!t<0C!#9:`:KL_atop_lt!#5y?1!z;a7ld!t5$!t|b8kl_startC45stdpp9bitvector;definitions;bv_unsigned!uL>N02C!#>?O<vm!tM%!yJ$!saP8m_vmmaps!y1<6modulo!s}Q6vm!z~`!wc$:event_postK!#6Va2ev!yA^!xS,phaseI!xS@2bv00!#4yC2C4!w6&5Lists4List2In!w,Q7vm_!x'$!uPa3elo!sidhi!#8Vdgrou!uDY!#6;,8mmap_len!t^a8ld_metas!#@U74True!#Fdg4kcnt!sngl!sni6LNsta!sp]3Gap5FLOOR!#48Qvm_limit!s]Q:live_bytes!s_Q;vm_reserved!s`Q=!yw$base_min!#7QT!se+!#OMP6VmMaps00C!#HA7not!}7bset_brkph!#E3k5!ty88eq_ind_r!sD86!sD%K!#Jv;!#D4=list02I!#6Y&9micromega:ZM!s1';!#:~$!uM$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!vp/!#BA53!vBN!wbC!u&76VarMap1t!t88!sD,2!sD@1I!sD?!xV75Tauto8GFormula08I!vnC7!sQ'0C!su;5eKind!#MH<uni!t\?4ki!{H%!t|D4K!t|L1!xn>5PExpr!{BF3Op2!xM?!uO$1!v6<8B!t\&C!yc@CZ!sT$Checker_sou!~h:2eq!#WV3!t\-bool!#Bd=!sF%1!tZA=!tZ0C!yu<4find!w%E1!w%I5!spE3!sIE!slF7!t^I3!zJF7!#AY75Fal!#ZA_!#Q{$C!#Xa,_aligned!#9/77f_equal!#FHa9kl!#W6%!sob4wcov!#Mm;7add_mod!#BF_9FLOOR_v!uk^3KEv=nstep_brk_invC6!#?|H3Sys2Mm4Mmap8brk_r_ok!#R_@7Z_to_b!t1X=with!tr$nextK!#C8PSyscallEffect01!tNW9brk_zeros!sdW:brk_unmaps!#C|P7MemCopy!#_m=3nat!#5CC2!#b,<eqb!#Dh`:!#Dh%reg!#Dik3!#Ola<!#_%%_Some!#P`b!xe$_of!snb=!z|%w_page!#REb7eff0_ciK!smb!#rT&1I!|a_0!#4/_Dbrk_model!~;$_grown!zo<>pow_pos_nonne!#jF<:pow!sJ'!#:c49SatDivModCZ_mod!sP&!s,&!|{<:comparison00!#8+<!sL%e!#<'E5!#3UV>!vO1!~:=sub!#RuTnoacces!#SWRwith!#b+&!x|[!#W-,abovef!#P2;sym!um=ltb!#cW<ltb_ge!#AXD4!}X\M!#UB$!#fj&_litC!#7d;fs!sC>snd!#6Qk1!w\f9kcnt_con!y3RD!#h6&_!y<qE!#3@1mbase'!t#vlimit'C5!#S/'!#S#%6PosDef3Pos3add!~p=pos_!}D$!{669False_ind!#Y#;trans!#Ly7!#bi$1!#7#_F!#B;/_noshrink!uD<8eqb_refl!#9tj2!|zbC!#E0%_!#pq,!v0`C!xn2sam!$,H<7eqb_neq!z6f8LN_frame!xx85proj2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition abovef (e : word * word) : bool := FLOOR <? ghi e.
Definition kcnt (l : list (word * word)) : Z := Z.of_nat (length (List.filter abovef l)).
Definition gabove (g : Z * Z) : bool := FLOOR <? fst g + mmap_len (snd g).
Definition mabove (m : Z * Z * Z) : bool := FLOOR <? fst (fst m) + mmap_len (snd (fst m)).
Definition lcnt (L : mled) : Z :=
  Z.of_nat (length (List.filter gabove (ld_groups L))) + Z.of_nat (length (List.filter mabove (ld_metas L))).

Lemma kcnt_cons e l : kcnt (e :: l) = (if abovef e then 1 else 0) + kcnt l.
Proof. unfold kcnt. cbn. destruct (abovef e); cbn [length]; lia. Qed.
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lcnt_le_len L : lcnt L <= Z.of_nat (length (ld_groups L)) + Z.of_nat (length (ld_metas L)).
Proof. unfold lcnt. pose proof (length_filter_le gabove (ld_groups L)). pose proof (length_filter_le mabove (ld_metas L)). lia. Qed.

Lemma lcnt_set_brkph v L : lcnt (set_brkph v L) = lcnt L. Proof. reflexivity. Qed.
Lemma lcnt_set_brkreg v L : lcnt (set_brkreg v L) = lcnt L. Proof. reflexivity. Qed.
(* [comment removed for export] *)
Lemma lcnt_add_group a len L :
  lcnt (set_groups ((a, len) :: ld_groups L) L) = (if gabove (a, len) then 1 else 0) + lcnt L.
Proof. unfold lcnt. cbn. destruct (gabove (a, len)); cbn [length]; lia. Qed.
Lemma lcnt_add_meta a len L :
  lcnt (set_metas ((a, len, 0) :: ld_metas L) L) = (if mabove (a, len, 0) then 1 else 0) + lcnt L.
Proof. unfold lcnt. cbn. destruct (mabove (a, len, 0)); cbn [length]; lia. Qed.
Lemma lcnt_bump a L : lcnt (set_metas (map (bump_meta a) (ld_metas L)) L) = lcnt L.
Proof.
  unfold lcnt. cbn [ld_groups ld_metas set_metas]. f_equal. f_equal.
  induction (ld_metas L) as [|[[b l] k] ms IH]; [reflexivity|]. cbn [map List.filter].
  assert (E : mabove (bump_meta a (b, l, k)) = mabove (b, l, k)).
  { unfold bump_meta. destruct (b + (1 + k) * PGSZ =? a); reflexivity. }
  rewrite E. destruct (mabove (b, l, k)); cbn [length]; rewrite IH; reflexivity.
Qed.

(* [comment removed for export] *)

Lemma lcnt_remove_group L a l0 : List.NoDup (map fst (ld_groups L)) -> In (a, l0) (ld_groups L) ->
  lcnt (set_groups (g_remove a (ld_groups L)) L) = lcnt L - (if gabove (a, l0) then 1 else 0).
Proof.
  unfold lcnt. cbn [ld_groups ld_metas set_groups]. intros ND Hin.
  enough (E : Z.of_nat (length (List.filter gabove (g_remove a (ld_groups L)))) =
             Z.of_nat (length (List.filter gabove (ld_groups L))) - (if gabove (a, l0) then 1 else 0)) by lia.
  revert ND Hin. generalize (ld_groups L). intros gs ND Hin.
  induction gs as [|[b n] gs IH]; [destruct Hin|]. cbn in ND. inversion ND as [|? ? NI ND']; subst.
  cbn [g_remove fst]. destruct (Z.eqb_spec b a) as [->|NE].
  - destruct Hin as [E|Hin].
    + injection E as ->. cbn. destruct (gabove (a, l0)); cbn [length]; lia.
    + exfalso. apply NI. apply in_map_iff. exists (a, l0). auto.
  - destruct Hin as [E|Hin]; [injection E; intros; subst; congruence|].
    cbn. specialize (IH ND' Hin). destruct (gabove (b, n)); cbn [length]; lia.
Qed.

Lemma kcnt_map_remove maps aw nw : In (aw, nw) maps ->
  kcnt (map_remove maps aw) <= kcnt maps - (if abovef (aw, nw) then 1 else 0).
Proof.
  intros Hin. unfold map_remove. induction maps as [|e l IH]; [destruct Hin|].
  cbn [List.filter]. destruct Hin as [->|Hin].
  - cbn [fst]. rewrite bv_eqb_refl. cbn [negb]. rewrite kcnt_cons.
    assert (kcnt (List.filter (fun p : word * word => negb (bv_eqb (fst p) aw)) l) <= kcnt l); [|destruct (abovef (aw, nw)); lia].
    clear IH. induction l as [|e' l' IH']; cbn [List.filter]; [lia|]. destruct (negb _); rewrite ?kcnt_cons; destruct (abovef e'); lia.
  - specialize (IH Hin). destruct (negb (bv_eqb (fst e) aw)); rewrite ?kcnt_cons; destruct (abovef e); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(*                TRIAL sem727 (statement change): at 727298f3 vm_reserved also holds the vDSO pair (at most 2
   entries,         bytes; KLink kl_resv), so the reserved bound is 2^30 +        ; and the run mmap base, which no
   step changes (vm_only), is at least mmap_base_min: the window premise of the NULL-hint grants (NFKern, option 4)
   reads it through mmap_top. *)
Definition LNstat (h : VmMaps) : Prop :=
  bv_unsigned (vm_start_brk h) + 2^34 + 8 * PGSZ <= FLOOR
  /\ 2^31 <= vm_limit h
  /\ live_bytes (vm_reserved h) <= 2^30 + 0x14000
  /\ mmap_base_min <= bv_unsigned (vm_mmap_base h).

Definition LN (L : mled) (mo : Model) : Prop :=
  kcnt (vm_maps (m_vmmaps mo)) <= lcnt L
  /\ LNstat (m_vmmaps mo)
  /\ (forall b l, ld_brkreg L = Some (b, l) -> b = bv_unsigned (vm_start_brk (m_vmmaps mo))).

(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma LN_frame L L' mo mo' :
  LN L mo ->
  vm_maps (m_vmmaps mo') = vm_maps (m_vmmaps mo) -> vm_start_brk (m_vmmaps mo') = vm_start_brk (m_vmmaps mo) ->
  vm_limit (m_vmmaps mo') = vm_limit (m_vmmaps mo) -> vm_reserved (m_vmmaps mo') = vm_reserved (m_vmmaps mo) ->
  lcnt L' = lcnt L -> ld_brkreg L' = ld_brkreg L ->
  vm_mmap_base (m_vmmaps mo') = vm_mmap_base (m_vmmaps mo) -> (*                TRIAL sem727: + (APPENDED) *)
  LN L' mo'.
Proof.
  intros (C & (S1 & S2 & S3 & S4) & B) E1 E2 E3 E4 E5 E6 E7. split; [|split].
  - rewrite E1, E5. exact C.
  - unfold LNstat. rewrite E2, E3, E4, E7. auto.
  - rewrite E6, E2. exact B.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma brk_model_next_limit' : forall h req r, vm_limit (brk_model_next h req r) = vm_limit h.
Proof. reflexivity. Qed.
(*                TRIAL sem727 *)
Lemma brk_model_next_mbase' : forall h req r, vm_mmap_base (brk_model_next h req r) = vm_mmap_base h.
Proof. reflexivity. Qed.

Lemma ln_brk0 L pbrk mo rsp mo' evs z : KL L pbrk mo -> LN L mo -> ld_brk L = BPUntried ->
  nstep (NBrk 0) mo rsp mo' evs -> LN (set_brkph (BPQueried z) L) mo'.
Proof.
  intros HK HL Hph Hst. destruct (nstep_brk_inv 0 mo rsp mo' evs Hst) as (r & Hok & -> & _ & _).
  apply brk_r_ok_query in Hok. subst r. destruct (brk_model_next_query (m_vmmaps mo)) as (E1 & E2 & _ & E4 & _).
  rewrite with_brk_next_noshrink by lia.
  apply (LN_frame L _ mo); [exact HL| | | | | reflexivity| reflexivity| ]; rewrite m_vmmaps_with_vmmaps; [exact E2| exact E4| reflexivity| exact E1| apply brk_model_next_mbase'].
Qed.

(* [comment removed for export] *)
Lemma ln_brk_grow L pbrk mo rsp mo' evs req a :
  KL L pbrk mo -> LN L mo -> BB L + PGSZ <= 2^34 ->
  ((exists cur, ld_brk L = BPQueried cur /\ req = round_up_pg cur + 2 * PGSZ)
   \/ (exists b l, ld_brk L = BPLive /\ ld_brkreg L = Some (b, l) /\ req = b + l + PGSZ)) ->
  nstep (NBrk req) mo rsp mo' evs -> dec_brk pbrk req rsp = Some a ->
  LN (event_post L (EBrk req) (match a with BrkGrown => req | BrkSame => pbrk end)) mo'.
Proof.
  ltac2:(KReplay.run1z (kr_t_LB_KCount ()) [] "#1#Yp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g0015S11g001SS12g002IS13Q!s1$3LS14g003lS15O1Q!sN$4bS16g005kf7f6f5O3g006oS17f8f6O2g0085S18g008QS19g008nf9O1g00:4S1:!sI$;9S1;g00;VS1<g00<4S1=g00<YS1>O1O1S1?Q1<Q!s;$=>S1@Q1=!s%'!sG&AO1S1B!s2%CO1S1DO2S1E!t-$=cS1Fg00>=S1GQ1!u2&>WS1Hg00?2S1Ig00?LS1Jg00@VS1Kf;!tr$A[S1Lf0O1O3Q1IQ11f5Q!u<$BeS1Mf0!sK$D1S1NQ1?Q1:O2S1OO2S1PO3O2i203curpB0120O2Q!tK'!s/-H!s}$JQ1Kf<!ss%NS1QO3!s@%g00EXS1Rg00F:S1S!s\%O2S1TO1S1Ug00FZS1V!sb&GbS1WQ1Tg00HDS1X!sU%f1f0O4S1YO2S1Z!u?+6Q19Q19!sD$2S1[!u4&\O3O2O2i211l!u/$1O2i221b!s3$2O2!vp$HdS1]g00IhS1^f5O1f9f8f7f6O5!t,$RQ16!ta$JmS1_f;f6f9O3Q1WQ16f5O2!y>$L4g00MDS1`g00M`Q1;Q!xV&@!s%1!xQ&aO1S1bO1S1c!s7%dO2S1e!t_$Nof>f=f<f6O4!vZ$`g00P9S1fg00PWS1gf>O1O2Q1`Q!s2%Q1e!uC&Q]f?!sd$7!sb'Q!s]$ReS1hg00SOS1i!z0-BO1S1j!tQ%kO1S1lg00SmS1mg00ThS1nf=O1O!wn$oO2!xS'1g00U_S1pQ1o!w3$Q1f!xW&8!s9$hQ!sp$V?S1qQ!sk,O2!sG$9!sJ$N!v>$AO1!wu&rO2Q1gf?!sO%!sS%!u8&!sw%Q1mQ1n!us$!t_$s!t_-Q1pQ1s!tZ5s!sa'q!sa-!tU,sQ!tE'@!tE'Q17g00W4S1tfAg00X=S1uf;O1Q16Q11f:f;f@i231an0112300020000O3f=O2f0!u$6@!tE,!t}/!sH-A!uJ'v!u95v!u90A!u93v!u9+C!u9,!t5:B!t5'w!t55w!t50B!t53w!t5+D!s?'7Q1tfEQ1uf?!v<+>f?fD!v74A!v7%!ta7D!t7%!t^5!sJ-E!u,'x!tr0E!tr3x!tr+G!w6-!sr1F!sr'y!sr0F!sr3y!sr+H!tn%!ud$IQ1ufC!ud+BfCfH!ud4E!ud%!tF1H!u^'!tC-H!tC3!sV-I!sV'!tT&KO1!~@$YBfLfKfJfDO4Q1Jp-0Q1KfLO1!#6e'ZJS1zQ1lO1S1{!t8&JO1O1!t$&!s2$!#6:%UQ1VfLO1g00ZmS1|Q!#74$}O3O!y\,f0!th0K!u+&3S1~!z$-!uN-!sH&S20f0!#8N&Q11fL!s5%!tF'MO1Q1}O3S2!zv/!sz-20Q19f0Q1OO2S22!sq0Q!s6'2!up%8Q2!vF$M!vT%HQ1GQ1SQ1{Q1{O2S23Q23Q1Hg00[OS24Q23f0g00[fS25Q1nfLO1O1S26!z?'g00\\S27f0O1f1!wi'f1!t[&8g00]_S29f0!x1%S2:O2i241epB0124!tS&1!u>$4Q1TQ1Yg00^bS2;fO!wG%F!s{&2g00_jS2<f!vV&=f3!t@+3!t@$f!v?$S2>pB1000pB1121!s+$2!#<n&!t6%S!t9$!sl$?Q1X!s4%Q!#</'2f1O4S2@f0O4S2Ag00a2S2BfP!t`13Q2<f2!t[%Cf4!t[+4!uu&Df3!t^%E!t^%i251k!t]$5!ti/O!s$0!#>s<!x}$NO1Q!#=k$!yj7L!{v'[!#>5'M!s3$O2O2!#=t&!#=o&g00b9S2Fi261x!}V$60005001112!s'%0100fDQ17fMfK!ws&8g00bUS2GQ2!#>1$c]S2HfN!yi&g00deS2I!t]+!u;'!u8'P!u8+!tn$2!|E0O!|E'!x05!#3e'OQ1ufI!#3e'HfIfN!#3e3K!#3e&2GQ!zz%N!t%$1Q2H!x6$!uC$!tu%O!tu7S!tu?R!tuA!t#'P!t#7T!t#?S!~s'J!t&7!uw&SQ1u!~v%!uw$LfMfR!uw4O!uw$!tV%!t}$!~_&19Q19Q2JQ1EO2!#?F&BO1S2K!#?I$2L!y1$eoS2M!xa'!#C1,cO1S2NO2S2Og00g2S2P!u/-!y8+giS2Qg00hbS2R!sG,1!tN$!ss+=Q1b!#3Y$SO2S2T!s;'!s%J!#J5$!#D\$2UO1S2V!t4%!s$:2S2W!}\$g00i\S2X!wB%g00jXS2Y!u>-!}B'!x%1X!x%?W!s`&!w~=WQ1ufQ!w~+PfQfV!w~4SO2!sg%!#;d%9!#;:2U!t6%!x-%2LO2Q!wn-2OQ!wV%V!sL'!s=%QQ!wL%!v>&Q!u~&Q!uy'Q!ut%V!ut1!sy1W!sy9W!syAW!sy,!vm3\!vm?[!vmD[Q1ufU!vm+TfUfZ!vm4W!vm1!uC+Y!uC9Z!uCAZ!uC/!s`1[!s`A!uE'!u{4`!u{?_!u{D_Q1ufY!u{+XfYf^!u{4[!u{2!u&']!u&A^!u&;c!u&?b!u&?nf`O1g00kSS2ZQ1F!#Rx8dO1Q!#T51^Q!#Si$!#SbIeO1Q!#S]+!u,&e!u,1_Q!#R[&!#;`2!#<K4!#?Z$fcO3S2[!sE$`Q1ffc!sR&`fcf^!y&+19f^!#Hy$!}P&g00lJS2\!uB,fO3!#78%J!t8&2!sL$cS2]f0feO2!#:H$eO1O3i271v!v`$7!uC+Q2]g00mkS2^fd!sT$1VfdO1!uG%!s$%S2_O2fX!v@>!w&1_!w&=!s_-f!s_5`!s_0!v\63!v\$eO3S2`!v\,e!v\+ef`!v\/`!#:$%a!#51'!vZ+`!vZ9Q!vU$g!vU'gO1!z>$!vP2Q2^ff!vK'f!vK1O2S2bf0!ud3h!ud5b!ud&!sN0i!sN%1!sN-cQ19Q1Mf1O!#G6&c!#C>6f7!v;$i!sB&!v8$iO2S2d!v;&ifd!v;/d!v;&e!v;5d!v;?k!v;'k!v;=j!v;'j!v;5f!#QS%!ue$k!ue%3!ue-f!ue&4!ue+gO3g00o5S2h!ug$!sE$5!sE+i!s;$]Q1^f0O1flfkfjfi!#\?/Q1_fnf1flO!#\:&hO2!vc8=O1O2S2jfo!vf/!#Z+&`fof!#RH,9f2!}V,S2k!vc0!#Sg$O1S2l!vf8q!vf'q!vf=p!vf'p!vf%S2m!vi,i282Hd!s_$8i293Hst!s3$9i2:3req!|T$:!v8%Q2iO1!v7%fh!v94m!vr&6!vr&fk!vF+g!#_Z%oSS2n!w{&oO1!s0$Jp-0f!}]+{!v]&Q1m!vd$!#Q2,pO!#Q2&!#]m-!#RH,!#_J$O3S2p!wZ6!sC$S2q!#R>0p!#R>0q!t2+rO!#<G'!su/2qQ!#R40p!#R4+r!x@&!#R4$q!#=h'GQ!#R%&Q!#Q|%Q25f?!uT$2:!#4W%!#Q47Q2;fs!sN%!#PTB2?Q2AQ2Bft!sV%E!sV-!#OG\rO!#OG:!#a'$S2s!#OE-q!#OE;Q2F!#O;<!sK%fRQ1Lf7O1f3O6!w#,7!xN,<!xN%!t[6!s@$f7!w_/n!s5%!u@'o!xH&!xE,!sM%!#[9+!}l%!t,/2jf8!sy/o!s5$2o!sh0Q2qfp!~E/p!~E+p!{x&9!#3l't!~U-Q2t!#=-/!~S+!s?$!#69<r!~Q'r!~Q=q!~Q'q!#692!#`c&f:!uo,?!vv<@!vv$;!u{/r!s5%!vv's!vv-!sg6A!sg$<!sg/s!s5%!sg't!sg+!se6B!se$t!v}/!va'`ft!v}&=!v}+u!v}0u!v};u!v}?v!v}'v!v}=u!v}'u!v};!u9,C!u9$>!ux/vf?!ux/w!ux5fwf@!sI/x!#4F'v!vD6F!}A%wfxO3S2x!vJ,xO2S2y!vM&x!vM&A!vM+z!vM0z!vM;z!vM?z!vM'z!vM=y!vM'y!#9w&{!zO6yfB!ui/{!ui&Q2hQ11fD!#4I,!uq-J!uq%|f|O3S2}!uq,|O2S2!#bw$`f|Q2!#<_-Q22!ub;2!ub?~!ub'~!ub=}!ub'}!ub&30!ub,i2;1zpB012;g00ooS31!uG3I!uG$32f{O3S3!{^-{O2S3!#s$%f{Q19fDQ!#xG%!#WM7k!#Me$!s$'S35O2S36O2S37O2S38!v,,37Q35!#?g&39!v0037!#?h&3:!v38}!v3'}!v3,S3;!v63|!v6'|O1O3S3<O2S3=O2S3>O2S3?O2S3@O!#:r+g010JS3Ag010jS3Bg011VS3Cg012BS3D!sI%2kS3E!s1%3TS3FQ3Fg0143S3G!uk%HO2S3IQ!sV'4RS3J!s1%5;!s-&\S3K!#ZV$2S3LQ!sv$Q3FQ!si$2S3MO3!s;'GO2S3NO3O3S3Og016:S3PO2S3QQ3AQ3BQ3C!t9%Q!t4$Q3LQ3IO3!s:'MQ3NO3S3RO3S3SQ3PO2g016fS3TQ3B!v6%UO3S3VQ14!s8$g017FS3W!ty%7dS3XQ11f2O2S3Yf1Q!s@'8BS3ZQ11O1f3Q!sJ%!z:$[O4S3\O4S3]g018`S3^!sL$g019>S3_g019bS3`!s;':MS3ag01:lS3bQ3bg01;LS3cg01;lS3dQ!sQ&Q3aQ!sG$Q!sB$<PS3e!tX%=;S3f!x1$=!vs+gg01=^S3hQ!sA&aO2S3iO4g01>ES3jO7Q1|Q3bO1Q3_!t27Q!tI9Q!tD$!s|'!y_$kQ3hQ3iO4Q3jO7S3l!t$,!si@!s^%g!s^+mO8O8g01>e!s\,cO2S3ng01?Gf0f2g01@9S3og01@SS3pg01A3S3qO2Q1IQ!s6%Sf0f2O2Q3qO3dg01B?!ty$ff1O3O4S3ri2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?i2@4__x!#BD$@i2A4__x3!s4$A!|X+!#6]%1f2O3S3s!s5+!{+$t!s5&2!s5%u!#Dd'!#Dj&?!s+$@!s+$Af0fEf|Q2|f2f6O5i2B7__arith!tl$BQ31Q34Q3@!tK,!{~<!|u+HO1S3vO2S3wO3Q3SO3!|$$Q!{{+!{s'!{T%!s+'Yf3Q!{Z&O4f1Q3\O4Q!{E&!y\<l!y~aiQ!{&,AO2S3x!yF&!s}_g01B^S3y!y/%O2S3zg01CAS3{Q!t/+S3|!{/JzQ3{Q3k!s^+}O8O8O8Q3nQ3r!y|%!yp%!yg%!y_%!yW%!yO90f2!#=-%1f3!s2%`Q1f!#3g$~Q3~!yJ2!yP<!#EG+!#=L$40f|f2f:fjO6!yV-8Q3?!yS'!xq%!xo3Yf1!xi,S41!xeDm!~cM{g01ChS42!s7$gg01DKS43!s4$!wi%?O2S44!s4&35O2S45O3S46O3!w;&!w4I!w'21O3S47Q1`f1!#Uj$36O2S48!#d\&!vr/!}>%f2O3!vV-9Q3>Q!}-<IQ3RO3S49!|k2S4:!v}8!s1%[!|s/!|nF!v|?!vq%!vw&!|R$2UO2S4;g01DnS4<!sE$4Q1iQ1C!ti%=O3Q!wB/2KO2Q45O3O3S4>g01EQS4?!#7]+!~<akQ3hQ4;!|H'4@!yLI!uN0kQ46O3S4A!tu$Q!tk/!}<\!#q-%f2!#u|'2K!z7&BO2f1O2Q3t!sM&48!s@$f3!yM-!}G:Q40Q2MfEfUf:O5!y_-:Q3=!tJ&3U!#6{:2!#6{0!s2'!y8`!#<s%!#6SK!#5i'g01F8S4C!zSVA!tA$z!wj'6!wlK!v?&!}h$Q1ff2O2S4D!#GB%48Q1fO3g01F\S4E!#5w@!wP$fEf:fjO4!wM-;Q3<Q1JQ3oQ1!#H/'!#>%$7!s;$U!#Gu&2O4!s$,Q1HQ!#JV$!#JL3OO2S4F!#Lw-4F!#Lw94F!#Lw&3=!#L-+eQ1MfD!w6$G9S4GfD!#N\$!#8$+IO1!#I;%!#LE$pf0!#Jz$1fO3S4H!u5$0S4IfefDf9O6O2O6i2C4Hreg!sC$Ci2D5Epbrk!s5$D!$Ci$n!#[p$001012!s/$00i2E1!sw%Ei2F4E!sY'F!sY=!sT'G4E!$FY&G!t/?H1P!wX$!t5%8!s+$9fgf0faf`O8!su'I3Hph!s3$I!tJC!uw%!sL7!#^[$!sL%f0O1!#s[AfO!#s[5!s;$!#s[+`!#s[=!t'@g!t'7g!t'1a!t':Q!#nx'!t$7i!t$7i!t$1c!t$4!sr9j!sr7!s;$WQ1T!$5X-0O4O2S4J!t1+d!#6R&f0O2S4!$,D%4L!tE/Q!#m|$!tB1l!tB7l!tB54!tB'MO!#nR09!sA$2S4N!tB&O!#^{0!t4$m!t47m!t455f1!t4%P!t4+g!t4&5f1O2S4Q!t4&R!#_H9;O1O2fmO!#Vh,m!sO&`fmfhO2S4SQ!#37&fh!su&T!#rN4h!#Y1>o!#U|&o!#Y1<n!#Uy&n!#_<9!#mN+!v93p!v958f4!v9%U!v9+j!v9&8f!s?$V!uB&W!v9/!su$q!su59f5!su%X!su+k!su&9f5O2S4Y!su&!#jM/2sfq!vz/q!vz+qfl!#70,fl!sd&[!#Y|$4\!vz0l!vz?s!vz's!vz=r!vz'r!vz:!un$s!un5;f7!un%]!un+n!un&<f8O2S4!$#D$S4_!#`:&!sE&=f9O!#_N$S4`!s=$!#v\'tfsfrfq!#sI3vf1!#fk$WQ16fp!#hc9E!zq$w!vu/w!vu+w!#vY&!#vG%!#v58y!vQ'y!#]K,4a!vT3x!vT'x!#Ef$b!vW/!s\$8!s+$9pB!#u|,4`O1!uW%fp!uY4u!v<&>f:!v<&fs!uh+o!uh$!#uy'wO!#uy;EO1Q1m!v%$3Q2v!~9-!#ug-FO!#ug$4c!zP-w!#uX0x!#uX0yO!#h8%4d!u]%Q1HQ!sf1!#uX1x!s6+4!#~c$!#uX&yO!#uX@GO!#uXH{O!#uXP|O!#uXmzO!#uX;GO!$Et1y!#uU9S4e!#uXHZQ1Qf7O6!tbBy!tb42w!tV/x!#w,<!sv%4e!wQ$x!s+$!#m609fAf=!}n+f!#4Q,Q4f!#D[:f!#4M&!#lG2!u7:|!u743!vg0{!u74!sn9}O1Q!#=k$!v#+|Q4K!sn+!s3%!sn,!u+$}!s+$!#m1+!ul%EfA!ul+g!ul0g!ul;g!#GI'0!ul4!ts,p+01@O1Q!#>G$!y[4L!#XY$hQ4N!u,+~!s3$O!#>S,!so'AO1Q!#>&$!so4!$Rd$4Q!sl'!tF$!s6$!~{-!sU,NO1O2!sy%!#6F+!s6%!#6I%!s3$!v<&IfE!v<+i!v<0i!v<;i!#:Q=p+01C!#7%%!s2%!#:W:p+01B!#7+%!s2%!#:]<!sp&!#:`27f3!#:`$j!vV8P!wG%kQ4V!vY/C!s6$!vY8Q!w0%Y!sU/D!s6&!sS4R!w-'E!w-2E!w-/E!w-&MfI!w-+!#>]-Q4l!w-;l!w-BG!w--G!w-@F!w--FO!#zwCS!vW%mQ19f;f7O2S4n!v1/GQ4^!#:l%!wd'IO1!s3$IQ1Uf0!wo3>f:!wo%oO3i2J1o!}k$JS4pf5!sR3PfL!sR%qfDO6!uC&4q!sM3=f9!sM%rO!#;&'!sH1QfM!sH%!#j7$Uf!yV4@f<!sH%tO3S4u!xR6Y!v$%vp+01L!xU2L!xU/L!xU&TfP!xU+w!xU0w!xU;w!xUBN!xU-N!xU@M!xU-M!xU3!#;z$!|c+4sQ4o!vY;RfN!v7%x!s@3?f;!s@%yO3g01HLS4z!sg$!xm%R!sS$1f0Q!$rs&!s4$f0i2K1pn200112K00012012;12;S4{fPn10112J000210!sG$!#>v$!tL3SfOO4O2Q4tf0!y2&1fOf<O3Q!tUH1!tP9|fU!tPKTfP!tP$!s=2Af=!v5%}f1!tg+TfAO3S4~!s5&UfBO3!$%J'VfC!$%804!$eV5f^!z>$5!xv$Q!z>2Q!z>/Q!z>&1fU!z>'51!z>/51!z>:51!z>BS!z>-S!z>@R!z>-R!z>9!vt$!$#%$1fSf@!v0$4~!v#&B!us$!u|4_!u|%2!s~%!u|1R!u|/R!u|&Gf0!u|+3!u|03!u|;3!u|BT!u|-T!u|@S!u|-S!u|5!uv$2nQ11fY!u\$!}77ZfV!yf$5!z?40fC!s@%5!#78&!vF,`!vF%6!xw%DO2S57!#7^-TQ19f2fE!#N<9b!se%8p+01U!w,2U!w,/U!w,&3fF!w,+9!w,09!w,;9!w,BW!w,-W!w,@VO2S5:!w0+V!z-612D!s+$Fi2L5Hreg'!s5$Li2M2b'!wQ$M!wF9YfU!~E7YfBO4O!#v3'Q52Q19fZfC!s:,!xd$Q19f[fD!#OZ'1fX!xY'1!v_'f]f0!sq-!wL+c!wL%;Q19f^f1!sI+!tr4_f[!tr7_f2!tr'!xP4e!t&%<p+01X!xP2X!xP/X!xP&`!$nz$!xP$=!xP0=!xP;=!xPBZ!xP-Z!xP@Y!|W-Y!xM8L!xM%!xY%i2N2l!xD%N!{Z2\fXO2S5>!x#,8!wH%Y!v}=^fZ!|w%?Q5?!#;3$iS5@!v<$!z\$!z4$p+01Pf_f[fSO7!vn+f_!vJ&!wE%pf_!vL%1fO3S5A!ve'Of[O2S5B!sQ0[!sQ/C!w8+!x]$2S5DQ1g!wu%1O2g01J2S5E!$mQ$!{m'1!sU$!w|&FQ5D!vX/!tr,`!tr2`!tG/G!tr,\O2S5H!sQ0\!sQ/I!tr,`!sS%J!tr&YO1O2Q!tm/W!$`V$aQ5J!tc,!zg6f!#H&&Y!zd2Y!zd/Y!zd&af]!zd+K!zd0K!zd;K!zdB[!zd-[!zd@Z!zd-Z!#H&6!w3$bO2S5L!vc0c!vc/M!w6,_O2S5NQ1HQ!y@,9fc!s>%O!vy&\!vy4Z!xh'!s~%S5PQ5O!w'8p!$Z:%!tI&Q!tI,`O2S5R!tI$!xo+9fd!s>%S!tI&]!tI4[!xD%eQ5S!t?'!xB6j!#4'$T!sj%!xE1]!xE/]!xE&efa!xE+U!xE0U!xE;U!xEB_!xE-_!xE@^!xE-^!#MI<pff!vj/V!vj,!$eJ%!xH,9fgfcO2S5W!vg&`!vg4^!x2'!#W@$S5XQ5W!vq0!t%$!$_N%!x$,9fhfdO2S5Y!t%&a!t%4_!t%$4TQ5YO3!wh:n!wh%Z!sh%!wh1a!wh/a!wh&i!$dJ$!ty$[!wh0[!wh;[!whBc!wh-c!wh@b!wh-b!wh7!vJ$f!{a2g!wu,!v\,kfgO2S5\!v\&d!v\4b!w_'k!ud&]Q5\!vf4p!#pS%!t+2lfhO2S5^!t+&e!t+4c!wb%[Q5^O!#W?8r!w`%_!sf%!w`1e!w`/e!w`&mfi!w`+!$i&-Q5`!w`;`!w`Bg!w`-g!w`@f!w`-f!|J?j!vM7ofkO2S5a!vM&h!vM4f!wS'!%?U$S5bQ5aO!#I^-fpflO2S5c!sj&i!sj4g!sj'p!tQ%5!$ij8v!w>%d!sk%!w>1i!w>/i!w>&q!#vb$!te$e!w>0e!w>;e!w>Bk!w>-k!w>@j!w>-j!{x:9frfnO2!v7&k!v74j!v7'!%Av&9fs!#n|$fzftfpfh!#A{&ft!vF'm!#m#$!#oG,p+01nO!#oJ$!uu$1JQ!#T>$!#TI%!tt&oO1!#V$2!#TQ51S5fQ1f!#TR$6!#TR,S5g!sx220O1Q!sT:Q1OQ5gQ5g!#kt/!t4$01200000!uj&E!#jv&p+01dQ1QfmO6!u@'!u81n!t>?!ss'!#^i/!uj$U!st2f0!slE!#^s$!#_D4vfrO4O2fj!tr'fr!tI-!$VG4|!#B;&oO3S5h!{;0oO2S5i!{>,o!{>&wfsO2S5j!$9T$5!}X$l!{D-k!$U~,5m!{G1k!{G&S5n!{J:21!{J,21!{J,S5o!{M520O2S5pO!x`-O3S5qO2S5rO2S5!tx$tO2S5uO!#sO,11Q!$SE+!$@`5!$S+14O2S5v!$@jc3gQ3h!$>B&i!$JA&!%Oc%2S5wO3S5x!$@4l!sr6m!$?FPi2O4__x4!s4$O!v^0!~V%!~}$3f2!#Qt+!s9%4f3O2S5yO3Q!$P=B!s+$Of0fxft!x2$!z\,}O1O2fKfJ!$Iq-5iQ5u!x6-!$FA1wQ3O!$P'=]!$Et`6!$C3/S5z!wma!$NE$!$W-'5{!$Erf!yv+g!$K2'!s},!$OO^8Q36f!zh$|Q3!#cQ&2Q!xT%!$OGJ!xT'f=fEfK!xG0lQ5t!xG-!$O==[!$Drg!$N}&Q!}0%}!vK4!$OmC!si&5}!$K6$!$O?N!v|4I!#;\%9f1!|^'!$OL$Q19f2!|^%~!#6r$60O2!w%>tfx!w%%K!$DY-5mQ5s!t>-!|I749!$YNC!#5|+5v!$O^-S6!$IOE!$MD-!}5W>Q4?Q5w!#5yf!xk+!$NA&4=!xnP!$O7-!$O='3gO3!sw$S62!t#+!t~+!}1S!#6t;0f3O3!#>t&9f4!#=t$4B!$O9$!#>7%3!$Gy%E!s8'!sT&3f4O2S6!sE&35O2f5O2!}tG!#7P&!#Cr+}O1O2Q2Mftfxf3p+01If1O7!z3-nQ5r!u2&!$VB,!$Z+D!#6XE}!sH+!$O:V62!$O:`5|!#Zm%1O2S64!#@V%60!#L0$!$O5D!vQ$=fE!}Y0oQ5qQ!$O4,!#A:&!#Cv$!$O7+!#@z&!$O:3!#CI$!#C<35!#Mt$S65!#KN-65!#KN965!#KN&5r!#JT+ei2P3HBB!t~$!$L`$Pi2Q2Eb!s2$Qi2R2_!$Lr$Ri2S2R5!s2$S!$N#DT2R!#?I$T!sREU2R!$i2$U!sREV2R!vX%V!sREW2R!$jN$W!sR?2!$N[&L!s+$F!s+$DfEf4f0f1f2O!$={$D!sD-LfFf3f8f:f9O9fUf0O6i2X2H2!st$Xi2Y2H!tH%YfWf0!#;X%Yi2Z2H!tl%Zf0O1!s<$!s0-!u-%!s6%012En2002!#zU$01010!$&b/4yO3S66!#R45XO!z~$7p+01K!#R41K!#R4-K!#3E%SfO!#R4&68!yd08!yd;8!#R4AM!#R4,M!#R4?L!#R4,LO!#yL<JQ4oO1f0!|?&4yO2O1S69!x/'2!x/'!wo&!$T>GL!sLHN!sL+1!sL,!$Td-!s+$M!sL?!$VI3of0fifh!$VI&!s+$C!t\H!$VhH1!$VhB!s+$2!$W6F!sD-2!uQ$!s'$!z760O1O2fb!z1%!#j,%`fbf]!yj-f]!yi9f]!yh>!%J:%2H!%J:$!yb8f!#b9$!%O>$!y\1!t6$[Q2_!%P|%eQ1uf_O!%P|&^f_fd!%P|3a!%\h$!%I_,!#bJ&`fffa!uI/a!uI:a!uI?h!uI'h!uI=g!uI'g!uI1!tb,!$@@&`fgfb!tb/b!tb:b!tb?i!tb'i!tb=h!tb'h!tb/!vx&iQ1u!%S^$!vx$bfcfh!vx4e!vx%!%J7&jf!#_0-f!#_/9f!#_->fl!u/'l!u/=k!u/'k!u/1!tS$kf!$Fp-f!$Fo9ff!tS?m!tS'm!tS=l!tS'l!tS,!vZ&mQ1u!$_Q$!vZ$ffgfl!vZ4i!vZ$!$Z7-!$Bf9f!$Be>!%IP%2H!%IP$!ty9o!ty'o!ty/!tE'j!tE:j!tE'2m!uP+qQ1u!%N&$!uP$jfkfp!uP4m!uP%!$XM0m!u;?t!u;'t!u;=s!u;'s!u;'!t-0n!t-?u!t-'u!t-=t!t-'!tR$!uh+uQ1u!$]G$!uh$nfoft!uh4q!{n%!tZ'p!tZ?x!tZ'x!tZ=w!tZ'w!tZ'HQ4aQ4b!tc&yQ1u!$[0$!tc$rfsfx!tc4u!#gq$!tN3{!tN'{!tN={!tN'!$Tf$!%^U:}O!%W23w!%^UP~O!$a@5!s;$!$gq+x!%^UFpQ2|!$nd,6:!s?+fw!s>/;O2fq!tZ>!uD1x!%\oFp!$P+%!sb2y!%\r:pQ4h!ta/<!ty,y!s>,O2S6=f0!t:6B!t:5{!%[H5p!$Ma&!%[K0|Q!%[<1pQ4k!tE,!tZ,}!tZ1>f0!t%0EO!%Yg2!u~$Q2g!#mt1GO!$^@;TO1Q1mfT!sj+!#k@&HO!$]X%6?!xT-!#R:-U!#o-$S6@!uA-!#@L&!sC$S6A!$^d/!s~$!$^g/p!$L=&!t8$B!#5n+!s{/6A!$^j0!sm$!s9+6!$21$!$^m%!sw&!u%&!$^p8VO!$^pGp+01KO!$^sO!#HE'!$^vip+01JO!$^y;V!u_%[!xm/I!%US_iQ1Lf5O1!$H$$!xc'5!xc,SO!%Q[14mf5!wb2Ff5!xQ2GO!%UM86!t#,TO!%R\:!s@$S6Cf6!t62G!s8$6?O!#4626A!|\6!}C$!|_/!$J='!%V{,V!tT<WO1O2!&?g$!tQ-J!s8%!ua-KO!%T8667f:!sa2K!s8%!sa-LO!%T25pQ4v!uD:G!uD7!u$,ZO!%UK2p+01Nf=!tE2O!tE5!s=$f>!sO2P!}_+D!to0!t@+]!wp%E!t~:K!#4}0F!u%'p+01Q!%Sp/p!$IE$!%Q0$!#w;+pQ56!t&:N!s>-!$LN,!%%a%;S6G!%&B2!$I7$6HQ4If|fBf9O6S6IQ56f5O6!$q9,MfBO!%TY$!sw-:S6J!$M^/!to'22!#9N-K!tL%!st&6H!s+$!s;%0!t1'!%]5$pQ6H!s`$S6LQ1pQ3!u_%S6M!#bb%!t4+f!#_$$!uN'N!sn'f!tV019f0Q!sc-!sX+!#^y%1fO2S6OQ6Lf|O6!tT&6HQ36!sY&g01K6S6P!s;%Q35!#n-4!#iP$!#c/'!%2WW5!#bC1!#b?:!uP&3!#__$!#au'f!#Ud$BS6QO4!$Uc&!uD,!w|$!uw+e!xT%!xA'4GfBQ6IO2O6!|#'6O4i2[3_!#\F%[!s+$R!#^ZD\5Ebrk!$G6$\!#VPGG!#_'AHi2]2H!%0&$]!s+$!%/:~!%/:/p!#B'&!#DC1!s>+!#DF+y!%/@Yp!$kK%!t17A!t11z!%/F:!#By'!t-:C!t-:C!t-1|!%/LHp+01D!sx:D!$pN'!sx$}Q!%/#1!#C?$!su4F!su:F!$oM'!#5s&@Q!%-]6p!#<G&!sj6G!$oH'!sj'AQ!%-;3pQ6C!#6M9B!#9Q5!tB'I!tB:JO1Q!%+U+!v7$Q!%+D4p!#;j%!%+0+p+01EQ!%'w01pQ67!tj:F!tj6!t$'MO1Q!%&B+p+01HQ!%&1$!#G5,OO!#G5;\O1Q1mf\O1O3Q6DO!#Fx8]!#Fx&R!u$,6E!#Fi3P!#Fi3Q!#:r%S6S!#AA+!sl1!#Fi4P!#Fi+!#WP&!#Fi'Q!#FiA^!#FiLS!#FiTT!#FiqRO!#Fi250!#F]1Q!$~[:6T!#F`HqQ1Qf5!$~[B!ws+!t\06E!t\2P!$~aB6TQ!#@v$!t5=T!uk56!t52S!$}_Hp+01U!$}b3!#B|'a!#A#$U!$}q,!tN$!$}t51!};+U!};:O!};3!tX4W!$}D35;!$}5,p+01V!$}8;X!$}8<!$JO$!$}80W!$}84pQ5<!u2:S!#3G=ZO1Q!${%9g!tG%!$z~/Z!$z~<!$Gr$!$z~0[!$z~2!#Gc,!$G^$!u$9W!u$61Q5TQ!$xz0^!$xz4`O1Q!$xH6NfJO4O2S6VfB!$xH'6VQ!$x1<OfK!sX%WQ!$we/!u9-p!u9>^!u9/!#CC&!tF'W!$uv-4qQ4y!$sl<4{fN!$sH;4s!$t^0M!$t^>4|fS!sp=xQ!$sg/RfAO3S6X!s5&S!$sg/T!$sg26X!v@9u!}:%Y!v'$S6Z!vF5c!vF5!t`$!$q~&Q!$q~%6X!$q~8pQ5d!wI:d!t%1!$p',W!sK$!xd7XfTO4O2Q!$oi6w!uC%[Q57!{;;x!sI%\!t`:f!u~&]!uf,12\!s+$!#yu$!$mI9WfS!$kU6W!$mI2dQ19fX!$mI%!ua%U!ua'1Q6\Q19fZf0!$hg<[fW!t77[!%Ig$!ul;z!{n>h!xN2!$jw&\!uf$!$jk%Q6[Q19fYfU!ti-54Q54O3Q!$j6$mp+01lp+01kp+01ef[fWfO!$j6-!$[k%!$iN+OfW!#4X/pfW!$L&%f!u@&8Q19!uj$2S6!$Y9&mO!$Qm2k!$Qm&!$\g%6^!#7k$!#@a+!tO%\!tO&!$i''OfX!tO2X!tO45>!tF&n!tF4l!tF'!$j1%5>!tF,!wO9{!wO>i!#6R2!u&$!&H@%!$g4$!$mD$!v_+!$l~&!$38$!ti0o!ti$!$lo1Q!$fZ'!$lA$!v#+!$k{&22!so320!$k{4!uQ8p!#NK$O2S6_!uW:m!#9'71p!#zl&!w;'!$iv1!$im&25!tk43O1O1S6`Q!$if/!sd$!$i?0!$i6&26!sj44!sj%a!$i9-!uX<D!x-=21!uU3!yw$!#}M%!$g0'!$g#&29!tX47!wz%!$fu+!s_$!$ff&!$f]&2:!s_48!$f]0!u4<H!u4+S6b!u755!u72!$iG'!$dJ&2=!tI4;!u&%!$d@&!sW'!}b&2>!sW4<!$cu-!tx<!%A5$6c!w1:9!w169fnfjO!#KN%2@!tG4?!tx%!$ae$!#`R/!tG/O!tG%!#:P92!#CH-!#]}$5cQ!#`Y+!#^y%fp!w'&eQ1pfl!s3&f!wB+gQ!#^d?1pf!|9%!sW+!%Y:$!#;h&!s_9Q1ff0!sX+i!sX/6OQ6ff5O6Q6ef=!#_D$5!vz%S6jQ6Pf!tt%Q6QO4S6k!#]N'6!#~-$eQ6dfF!#bc-5!$sn%6lQ!#bV&!tT&6jQ1pQ3!yb%S6m!|='!uh+6g!uh5!sM,!u^F6h!sVRi!sV9!v446jQ!ur%p!uY&!sX$!u4%P!s6%!vC'!#`h-6l!t%,e!y;$fc!#`G$^3_H!#@f$^i2_3_!$>4%_!#^wGT!sLH[!sLHV!sLHR!#a9A!$A>-\fDf3f0f1!$:A%!#>l$!$A0'O8fS!$@h'X!sB$Y!$A@$!$@z$!s8$!$@t\!$@g/!#<M,o!}t%n!}\-!}t-1]!s>,O!$>{4Q!$>l5R!uc&!v]G!$>l~!$>l8!#e^$!$>V~!$>V~pQ3!#<96f!#sd,!#9G$6:Q6;!$-d%~Q1u!&F5$6Q11fwfxf}!$-d3zO2f0Q!$%{-z!sz,g01KW!s@&2M!&qCK@!&q@&!s+s!&r,A!s$\S6oO3!#pk%!us%!v'%:Q35!u|$L^f}p+01Bp+01Ap+01@f~fw!#\x%{!s%$!ws$3pg01MiS6!|S$Cg01NfS6qQ1lf~O2S6rf0O3Q3q!#=f+!%V@$g01OLS6s!s\$Q!sM%!sJ,3!tJ$g01PNS6tf0Q3T!'',&4Q1zQ1iQ!'@I$O1O2O1S6ug01QLS6v!sq$!&~K$p!%U|%1S6w!uK$RJS6xf0Q6wO2Q3Tg01SIS6yO1!t,+g01TAO2S6zO1S6{O6!z:&4Q15O!#iT%3T!s3$!#E#&i2`1!#o`$`O2!v<5Q!v7%DQ!v2$!sh$O2S6|!v59BQ!v0%DQ!sH%!v02CQ!v'$6uQ6v!sH$!u_,D!u_%}O3Q!uZ%}!uZ$Q!uU$!u@8A!u@3!u;%!|Z%p+01FQ1up!#pU&!|`$~!s5$p+01E!|f3!u4$!#BN$!us4F!us,BO2S6~!us9D!us&FQ!sH%!us2E!us0~!us/F!us$70!us'70!usCC!us3!u&3G!u&,CO2S71f1!u&7E!u&&GQ!sH%!u&2FQ6tf1!u&&71f1!u&,!&JK$72!u&%1Q72!u&CD!u&1!wo,J!wo&D!wo'!u+$!s8$p+01I!wr7F!#M|&!uh+I!uh,EO2f3!ue7H!ue&J!sR,FO2S73f4!ur4IQ6tf4!ur'3f4!ur,J!ur%4!ur%4Q74!urCG!ur3!tc-I!tc&K!tc,GO2S75f5!tc4JQ6tf5!tc'5f5!tc,K!tc%6!tc%5Q76!tcCH!tc/!wU,N!wU&H!wU/G!s8$p+01M!wU7J!#RS'2!uA&!uI$M!uI,I!&bK$!uF2MQ6tf8!{{'!sR'JO2f8!uP,N!uP%7!uP%8Q77!uPCK!uP1!t?-NQ6tf9!t?3KO2f9!t?,O!t?%8!t?%9Q78!t?CL!t?,!vg,R!vg&L!vg/K!s8$p+01Q!vg7N!vg+!s5$PQ6tf;!t}3MO2f;!t},Q!t}%9!t}%;Q79!t}CO!t}-2h!#;K$T`S7:Q3pQ17!s+$0f0Q2]Q1L!u2,O!ta$p+01U!u21S7;!t#%VO2!sc%g01U@S7<Q7;!s[$O2Q1JQ10!#xd%VO1!#gC&0!#j[%!s9$!%/X'0f!si$]S7=!#aF21!#PX%:O2O4O2S7>p!%F~$n2!%0/0212!tc%!%0-57?Q2]g01VfS7@f0!u4%WO2!td3W!td3Q7=Q!t@%Z!t@=W!t@7AQ7?Q7?!%0r=5:n!#E,$0020100!s4-00!t#$R!#uK&g01X!%Yu$!w_+Rp+01Np!}p$5Q1GQ14Q6zO1S7BQ7BQ16p-!sX$O!yu,SQ6t!ym,PO2Q6ug01Y<S7Cg01ZDS7Dp+01U!sE&!#?Q$23O1S7E!yy'f0!yx+!s{%g01[QS7Ff0!t&,UO2S7GO2O3!yP-100i2a2ci!uJ$a!#?f$!t|2P!t#,T!t|0Q!t|$Q7CQ!tr%!#y=%2O1Q!tj=TQ!te1VO2S7H!te5!t_%!{q+Q7<!{l,!{g$Q!sd$!{l1!td'!{O/WO1Q7AQ2]Q!y},X!y}5X!y}=[!y}=X!%5k57AQ7A!yz>!$hL'WO2!z+1p!%`1$f0!wF0R!v[,V!wF0S!wF2Xp!%`q'!wF=V!wF2XO2S7I!wF5!w4$!&+s-p+01Zp!zI'XO!&+m&!#me%6p-0f1!t6,YQ6tQ7H!to0[!tO$!to33O6S7J!tr/YQ7Ff3!tr,[O2S7KO2S7L!tu5!y73f2p!%XQ&\!y45W!y42]!#5]4]!xx=`!xx=]!#3w6M!z51^!z55^!t;=a!t;=^!z57MQ7M!z5G]!z57YO2i2b2SHpB112b!s+$8p!$&k$!xt3Yp!#5L&WO3S7N!xw%g01\X!#qv'!x6$X!xr$G!xr0!yY%!xr32!zc$2n!xo+1!sm&f0!{Y0WO2S7O!sw0\p!%er'!sw-4O6S7PO3i2c3rsppB012c!ss$fD!#CC&HfD!$$H&3Q6x!s4,!#=R0S7Qf8!#_y%3Q7QQ!zk,Q6tfE!su'OfE!$$g&!su$E!$$u,!su0!~/&f1!uQ0YO2S7S!uQ0!%bI,!uQ-6O6S7T!tQ&{fH!si,ZO2S7UO3!$#V/3Q7RQ7P!u%/F!u%'IfFQ!%XM%!u%$!s4+!u%3V!x8$I!tl0]!xQ$!tl35O6S7W!$#l%3Q7BQ13g01]aS7XQ7B!%vo$d1si2e7eff_reti2f:eff_writesi2g9eff_zerosi2h!sA$unmapsi2i!s4$copiesi2j;!s4&yins!{a$d00016012e12f12g12h12i12j!xo$4S7YQ6tfG!uv'SfGQ1q!$k[$Q6x!s4,!uv3ZQ7T!$&F&7BQ6{f6O3S7[!u\&14!#=%%\!uj$XQ7\f0f2!taI]Q6tfH!ta'UfHQ1q!$ki$Q6x!s4,2S7^!td2_!w\$U!w\0!#7N$!w\37O6!$'c&7\Q7^Q7EO3S7`!wl'!u-03!u-IaQ6tfI!u-'KfIQ1q!$n=$S7bQ6x!s7,!vl3c!u-$K!u-0`p!%ca&S7d!u1/8O6S7ef2!u4,bQ7d!yw+1{!u1&1{f0f5!u1IfQ6tfJ!#IK2\O2S7gfJQ!%\^%!wF$!s4+!u;3h!u;$g!u;0a!sm&!wC19O6S7i!'2?$!}i$JQ7g!}v+!#Q',]O2S7j!$07'{fL!sB,^O2S7k!#rw%{!s>,_O2S7l!u}$!v<$!uG/`O2S7mf0Q!%ZE%3S7n!t{,e!sI&O1S7!$3U%7\!#VI$1qfs!ui$!y=%p!{],?O3S7q!tm&!#=9,cO2S7r!#4%&!s+10122!tl,7lQ7lQ1q!'1\$!t],d!uD&O1!uw'!sV&mQ7m!u8+Q!ty$2n!ua3aO2S7sQ7s!u2'!{;%!uI&!sN,bO2S7tQ1qft!uW-u!uW,@O3S7v!uW%!s],dO2S7wQ7w!uX3!$>A$!t5'!tM,!t$%f0Q7u!t|'xQ7rQ!$5'&!tl'!tB$AO3S7x!tB3eO2S7yQ7y!tB,!t<$7vf0Q7x!s}$BQ6{Q7B!sa3fO2S7zQ7z!#t=%1Q3oQ1{Q7yO2fB!%2Q$k2H!%89$ki2l2H!sO%lQ7E!#pV'!'z'$X!wi,!%eD&!#E+$!#q4/M!#q4F!#qHI1212`0!#lh$01!#>I-7W!|E+GQ7S!v70`Q7P!%0r'3Q7WO2!t2&E!sY&EQ7O!|O+7!$L2$!#]U,]Q7S!#b6,!#Y@&\!#Y@%^Q7U!#`/&!#@o&^Q6tf2!#5Y+2!#5Y'Q6x!s4,!#Ub73Q6tf3!sb'gf3!#3}/3!#3}8Q7iO3!#Fr-p!#<w&]!#FW1c!#FW4c!#EB<f!#EB<c!#FW6{!#FW0d!#FW4d!t;=g!t;=d!t;7|Q7{Q7{!#FZFc!#FZ6_!$90%bi2m4Ersp!s4$mi2n4Emo!&&W$ni2o3Ho!'m2$!&=Z$`!y40\Q7IQ7I!y54[!y5&]Q7S!zQ$!y6/]!#=7+6vQ7UQ7UQ!#=s,!s5-!y9<!#;n%!yv$Q7K!yw/!s5-!y<3eO3g01^_fn!u2%!wM%!%Mw%QQ!'$4A!%\]%2!s65YO4!&pIn!%Vn$!'0H'!$N1$7}!%\al!sr6}!%H#Q64Q3sQ4D!#:x1!%Ga,p+01bQ6nfgfk!%Ge&g01`1S7~Q1?Q1dO2S8!+&O'?O2S8!&ux$f!sB$!s?'e!#~u&S8!s/+3!sN'!s\$4Q2Fg01`YS85!t$%f1O3pB0000i2p2Ha!u1$pS86Q!sS$!sd'!t%+!u&$pS87Q!tj&DO2S88Q!t_,D!t_,E!t_,9!s/':!t#&!tO&D!tO,!tI';!tI1E!tI3<g01a=S8=!$&8&m!%sJ%8>!$<X%!s_$8>!s1+1:O2S8?!s4'!+&w+!#=[%1:O!%BN,1000Q!t+,!#<~%S8@!#zG%!t+%@!s1+35O2S8A!s4&6Z!sp2!vF&<Q1kO1S8BO2S8C!vN,8B!vN,;Q1?!s7$S8D!vY,!$[6%S8F!vY08B!vY5G!vY0!sk,!vY'HQ8=p!$Ka,8!%G@%dO2Q!u8,]!u882NO2S8I!u0,2N!u0+2O!t},J!s/'K!t}02N!t}5L!t}0!sk,!t}'M!tI'SO2S8N!tI-S!tI,T!tI,O!s/'P!tI1S!tI5Q!tI1T!tI3Rf1Q3og01ang01bTQ!|R&O2Q81eS8SO1S8TQ8Of4Q!s3%UQ8Jf8!s3&VQ8Ef=!s3&WQ89f@!s3&XQ8!%l#0!#6Y/!'8@=!s%+vO1S8YO1S8ZO1S8[O!$|2$!s_&!sV$8[O2S8\!s:1ZO2S8]Q!'Bi$!%^V'!tF2!sQ%YO2S8^!'/l,NO3S8_O3S8`!%_61!#8R:!s+/XQ11f6O2f6!'%v,!':#-!'&61!#9+/6!sl0!|z$af4!'0o-!#9<bxQ3hQ45!%i+&8b!#9/`!%om&2!%0c$8cQ3h!'1A%6oO2S8d!t8+e!%a%h3x!%`$$8c!#;@g!u7%jO2S8fQ3{!'30jzQ3{Q8f!us+g!#=6e!su+!srC!%nI+g01c5S8h!tAY!v+-S8i!sVBgQ3{Q!'7I+lO3S8j!$|j&!%dm%!s$'!%duRi2q4__x!%]&$qi2r4__x6!s4$!%c#&!s%0IQ11f2Q35O3S8k!s6&5Q6oO3S8lQ18Q63f6O2Q1`!&xy$!$TP%9O2S8m!sV'f:O3Q8mQ1HQ1`f7f8!sW&Q8D!#<12!s+D!%ed7!s+$q!s+$r!%|-$4Q2M!#=G'p!&d<%2Q1:p!%aD$!$LM,!s@$S8nfafbfqfufy!$8R$bO!vk%Bi2s7__sat1!%fR$si2t!s7&!'7r$ti2u!s7&!#Ob$ui2v6!s7$8!s6$vi2w!s6%!#Qd$wi2x!s6%!sg%x!s<'y!s<%!t6%y!sb'z!s<%!$Bi$zi2{!t;&!$A-${!tA'|!s=&!%_:$|i2}!s7&!'@I$}i2~!s7&!#D]$~!u3&30!s=&!tk$3!s|%sfQfPO!$E&&7\Q2Rg01cYS8ofnQ7gQ7gO3S8pO1Q2R!#PP%!sR,5Q!s@$3AQ23Q1X!$8k&qfnO1!#V/$g01d\S8!wH$\Q5ZO2O2O4Q25!'$a%!st,g01e9S8r!sy%8r!t;01{Q1m!s@%1m!s@'!$xw%!s=%7gO!$\o2!uD$Q8ofoQ7jQ7jO3S8s!u?%o!u?5s!u?8o!u?'Q!u:%]Q6n!u:,o!u:2Q8r!so%8r!t10!u5&s!u5%o!u52sO1!tl$!u3'!#T/0!&B4&!#T//dO1Q7|!#S-0eO!#S-3e!#S-<h!#S-<e!#S-58tQ7|Q7|!#S-<S8u!#S1+dO2S8v!#S44`!$-~&!wb+q!#`B$!%Rx$R!#`F%!w_0ofr!#`6$O3S8w!wl8r!wl2`Q5_!wl,r!wl7w!wl%r!wl5w!wl%r!wl2wO1!tR$!yy4!tq$sQ7sQ7sO3S8x!tq8s!tq2aQ8@!tq,s!tq7x!tq%s!tq5x!tq%s!tq2xO1!tR$!y]7b!#5B$!y]1h!#Zf4h!yI=k!yI=h!yI7y!z^1i!z^5i!t;=l!t;=i!t;7zQ8yQ8y!#ZfFh!#Zf6d!zX/!xA$uQ7rQ7r!zX$!x>5u!x>2cQ6Y!x>,u!x>7ofvQ!#ff%S8{!xK%v!xK5{!xK%v!xK2{O1!sa$!z<1!s~%wQ!#fJ%S8|!s~%w!s~5|!s~%w!s~2|O1!sa$!yI5f!s'$!yI2l!yI5l!x4=o!x4=l!x47}!yI1m!yI5m!t;<20!t;=m!t;7~Q8}Q8}!yIGl!yI7h!yI-!wN%y!#jD+gO2S90Q90!yV$8r!'5n$!wX1ofz!sW,hO2S91Q91O3S92!wr%z!wr1!s=$9!$@D/!so'!#kf,iO2S93Q93O3S94!so%{!so24O1!sG$!xa3j!s'$!xa120!xa4!s9%!wL93!wL<20!wL695!xa0!%/w$!t;11!t;=4!t;=1!t;76Q95Q95!xa>5p!xW5l!$BT'!w5'}!w5,kO2S97Q97!%c%$!&+V$!|o/of~!sT,lO2S98Q98!sT$98!$B@&Q3q!$B;1!wH/4!wH54!v3=7!v3=4!v379!wH15!wH55!t;=8!t;=5!t;7:Q99Q99!#?-=9;!}-+!xN$!wU320!$@t&Q2hQ12!#jB$21!w',mO2S9<Q9<O3S9=Q12Q17Q9;f0O2S9>i313mo'pB0131!si%g01f3S9?Q8o!$pA%1O1Q!si+@!zW&S9AQ12Q9>i321m!sg$!&JF$!+VE+Q9AO1S9BO1O1Q2H!x403!x453!vw=6!vw=3!vw7C!x414O2!w0$CQ9C!w3=!#MD$HQ2IQ9BO1S9D!tZ'!%6F%!u705O1Q9:!t616!yD56!uK=9!uK=6!uK7EQ9:Q9:!yD?FO!%<b$S9G!u+$!+K61Q!xD/4O!y<,2!x|$HQ9HO3!vO&!$_W%!#|t+1!%A4&S9IO!z,$2ZQ9@Q2Z!xb+f!$~d%HQ9;O1S9J!z[&7Q2hQ7\!#>x4p!$\b%!#>{-mQ6!#F-%S9KQ25!sJ&O3S9LQ7\!t;%f0O1Q!t-+1!$t@+3p!'oZ$fmS9MQ9KO1Q1<Q1>O1Q1f!$JC/0!u&%!t,'!xk$1Q18f0!t#,!$sT%p+0!%D\%8!t2+Q9M!u@3A!u@2nf!'=P$4!tSH!+q>%!tK-g01h7S9NQ3p!t<6!vV4!tt$O2S9OO2S9PO4S9QO1S9RQ7:!v?&9!&>S$!$fJ%hSS9SQ2MQ19!#Ut/AO!~>$T!u5%Q7:!$vZ0!v+,I!th$!si&f0!um'!~'%2S9U!sf3!{m&H!sa+!$mX$!sI$Q18!&F?$S9V!#jn%18f0f!tZ$W!sX,!'ha$!s{%1!{\$XQ9V!sF,3f2!sF0g01i!%V<%!&[_%!wE%!|C&00i331ypB013!tu%6!tu&9XpB1!s;$1126f0!u]%!uS$Q9UO2Q80Q83Q86Q87Q88Q8:Q8;Q8<!#oy,mp!%o5$O2S9Y!#q&-9YO2Q!#pw6p!$af%2S9Z!#p}Ap!$d=%2S9[!#q$-9[!#nc/b!sh4!~@$!#o?024!sZ/!%$s$!%`8$!sd3IQ8KQ8LQ8MQ8NQ8PQ8QQ8RQ8TQ8OQ!#lJ$:Q8SO1Q89Q8W!#l35!#l0:8^O3Q8_O!'}7H!s+$8af5!&Jh,9\!#j?16!#|#b4;!#ii/!#e__5wQ3hQ!#iK'!&KKi;!&JJ1!#hIe!#iN%BO2!sz4!tbFkg01iPS9]!tp&3kO3!&L>7!#fIT!s+$qQ!yf2!#;/$3Q3!%CQ'f3Q6oO!&LW%f3f5O2!#f#,7O2S9^!sC&4Q8qf5f4O2O2f6!#eo?!#e]=f0!}w0Q!}L%_Q1:Q2Mp+02>p+02Cfpf!#6_$p+021O!#cc$!&G=$!+0O$}!#d,$!s+$w!s+$x!s2-y!sD-z!s+$!#d6%!s+$|!sh-!#cm%O!#d4$EQ6_f{O!%tC&9!+8#$j3S9`Q9O!#4uJD!uK%!&9}$S9b!#3t&a!#4x=!#4M%c!#4x5S9d!#4{2!#6#%e!#~g$9f!t0'e!#4J0!sZ0!#6&%g!#4Z5S9hQ8CQ8FQ8GQ!#}h&!%:<%S9i!#5R+5!#5R47!sv8j!#5UFQ8VQ8EQ8WQ89Q!#zd7!#5W;\O3S9k!s=&8]Q8`!#yv,!#5eE!&hM+8a!#x{A5Q!&hfH!#x2h!%%r'!+t-$9!$M=$9m!#5gsk!#x1'9m!#5ggg!+4^/!#6[fg!#w/SQ!#w&Wz!u|$]!v5'gO3S9n!tJ'!sa@9nQ3{Q!#w#9!#7Zh8kQ!#vJ$19f2f4!#6z$Q1`!&ln$!#7O%5!s0+8O2S9oQ1!%N,$fQ8qf6!#7n$p!sJ%9p!#vWP!#7r@!#vF1!'W1$9q!#vI$2Ep+02@frf!%-P$p!$xA&!#R6%;!v-$!#7|$s!#7-$!#7L,!#8&kp!#tf,O!$Sz%!#H\,!u7%g01k?!#JT%9!%b$%!s>'\!s>0!#Hx'e!so'R!s5%O4!s7&7:Q9R!$O9$!s4%3p!x/%!#L~$f0!#LRE!,=[%Q2HQ9FO!%uJ+1U!&]P/5!sA+7Q1!&W3$1Q2HQ7=!#{0$5O!&>f$!sR'!&>i'!#TH'1J!s%$!&>[5f!&:@2p!#L=$!&>YJf2!%s'629!#T$'r!s},3!%y=;O2S9s!%q`%1!#cF,!#;N&!#JY,3!t608O!+Z+40Q9cO3S9t!s9+Q9[!%ql228!%ql2!u&%}O3S9uO!#r#'!sl1!%ql328!s9+9!%d\$!%ql+!%QB%1!%ql:!#=F&3S9v!%qrG2;!sT%w!%quO2<!s\%x!%qxl2:!xM+y!v=-g!%o6029!&9ZXS9z!|X&1f!|:,F!|:,1JQ10f!#\J39!#\J<<!#\J<9!#\J6!$P502:O!t;4:!t;==!t;=:!$of59{Q9!$P2=S9!',2$B112Hi344HprepB1134f0!~18g01l9S9}!~7+S9~!w[,1!~:$S:0!~=HQ9}!~>$S:!xr48O!&&?-p!#3=$!~>$S:!~A9:!#oJ-q!#Gk%!#Gu,!}E17!~9+S:4!tB/!%lK'!ur1!u[/5!u[&5!u[C!uM-f2!{9%:6!sn,6!uH+7!uH7!uE3H!uE+H!uE,f!#3\%:8O!}Z+!s>$4!t>&9!t>%!#bz,p!%ZJ'::O3S:;!~L7!#e\&!#j/'=O2O1S:<!&u'-!|O-!%7L$:=!|R&!{5&f4!{,;AO2S:>!{0;>!{05O1O2i353BRd!z^$5i363HBR!s3$6S:!#?I$H!zz,T!tI-!x:=7!x:&@!x:,S:A!x=D!%1r$f!z6$B!w0&C!s|,8!xH$S:DO2S:E!xKGJ!xK+J!|c$:F!t701O2!xV&G!xV1!sF&4O2S:H!tW&I!xa8N!xa%JO3S:K!xaH?!xa%L!t2&!zh$M!xl8M!xl%NO2S:O!xo$!xd-4!xd,BO2S:P!xd7!#44&35!x?'Q!x?3!x9C:!x9&R!}MN!%7&23!'_2$S:S!vj&T!t-,;!}e+U!x@GM!x@+M!#4+-!t>$2@O2S:V!xA&W!xA7!tb,5!+:\%:X!tb&Y!xN+9_!#mJ6!x96!'|f%!t#14!'|<%:Z!%dH'!#Cm$CO!t\%!xV4!%=$$:[O2f!#80&!#h6&!&Bw2!+Z%E!$ElA!'7&/:\!#^VOzQ3k!+Sz3!#MdFS:]!uG&9W!uw+f1!,T1$!#L@4S:^f0!vT&DO1Q:[p+01c!#[R%B!#Gn$!x?4!#^J$!%>#':_!w;%2O1f>Q:_O1O6pB0!{r$0!{r$`!tk$H!s5$!&|r$!$m-$!%Zs-12K01!%Zs$;12;!sF$Kf0O!|B@4!|B&a!|BP}!zG&b!so,5!|'+c!|'GG!|'+G!|'/}!{x&d!{x+!t2'!#4{1K!#4{$eO3S:f!{hH<!#4{$g!&O5$:]Q!x$->O1Q:=p!']=$!x$%!wF1h!wF/!#::$J!%^b$!w<$f2f1!uB$fl!$cp%J!sW/!uA$!&di7L!,<2$!#M933!w]&iO!#A}G1Lf!~=$!#MA%9y!xO0!w^&j!w^7S:k!sm'1f1!#LI$:l!s9+Q9[f1!#LI31O3Q!#L4&S:m!#3A/:!#3A:H!#3A$n!#3A/!wM1;O1Q:np+01Z!|O/!#GS$2!#GS'S:oO1fn!s;&!|;'!|+00!{^%!w=:7@!w=1!w,K!t?%!w,%!vm;p!|;$!v`0Q28!#O=48!#O=28!#O=>9v!sM'!,bp$!|`$!#Zn$!&Pm$!,bh+!t]&!#OO/9w!,`j%2=!,`\&2D!,b2$!#OP>9x!s]'Cf!#tn&9f5!+\'$:q!,a;$!#O[HS:r!#LI-!#H39!w,+5!we0@!weL6!{l-:6Q:DO2!#4<>!&b3-!#BY&2S:s!wu-!#iv/!sF&tQ:q!x@2<!s9+:!,&'&:q!%|o/1!#TW>!&f`$!xQ06!w7+6!w7&u!xTB!#T}1!,>S$!xf+8!sv+8!sv&v!xpE!#UB1@!sy/C!+O:$!sy$9!sy&w!y&O!t2&:9Q!#Ef=:L!#K7&!#E/%!#JxCCO2S:x!#E:6S:y!u<$!#J{8p!#ET,!tQ$!#JjG!z9+7!#7o79!#7o%z!{%,S:{!{+B8!{+&S:|!yh$!#Jw,:!#Jw%}!{?C7Q!#OC$!+3&,6cQ19f7!wq%;0O3S;1!{'0>Q!s<%!sm$:!&0U&;0!{-&?!{-EM!{-5!z6&:v!z|QA!z|1!$'S&9f:!u6&3!z|TB!z|1;!sy+;!sy&4!z|GS;5!{#3!#N-8!+D{$;6O3S;7!#@1GAO2O1S;8Q!#M|9O!#];,!#Mv8DO2S;9!#MvF!{H3!{B@:!{B8<!{B%;:!#7EK;!#7E-!#Mp,=!{<%;;!{<C:!w$0!&1n$;!&ms-Q6dQ;3!#7C1A!s9+:W!{;'3!{;&B!{;EP!{;5!yR&;4!{;QD!{;1=!z@+=!z@&=!{;TE!{;1!$~\&9f>!,S?$!#76U!#Pm,qO3S;>!z{HD!z{%?Q!#P\3E!#DA:SO1O1S;@!#DA=FO1Q;@p!'u[$!#Mj/!#MK$EO2O1f@!#MK5!su$!#MHi!{#+4!{o86!{o&A!{oL5!{o/!#M\,7!#H|&;B!{oA4!{o0IO!&y#9!sC+S;CQ2D!{~2;!s9+:!+`<'!&E4&<!{~EJ!{~5!#DT%:q!{~Q>!{~17!|l&0!{tT!#A&/C!#9r+!{mW!#Q/8M!vl%DO3S;E!th5S;F!|&6>!|&%G!#R<$;H!{K2@O1Q:Np+01_!#Q56!{0/!#Q2<Ifn!#Q26!zO%!{;=1Q!#l7+;IQ!#l#J1Q!#@0$;JQ!#kU9;K!sf99r!ze,9[!#r218!#r2;S;L!#klE;IQ!#k\D;JQ!#k7:!ug;Uf3!#XA$;M!u4,:t!u42<!#t@<!#hmN;I!#La/S;N!u>=E!u>RQ:M!u?&O!u?,6c!u?2>!u?&S;P!uB7!#epG;IQ!#e`D;JQ!#d{:!u9>Z!u9&Q!u9-d!u92A!wR>!#_4o;IQ!#^|D;JQ!#^V:!sU7:b!uP,;C!uP2;!uP>!#]>b!#3$62^!#3$,R!#3$K2^!#3$%S!#3$;TQ2F!~3GR!~3GS!~3<!sI$;MQ!#a_=:g!,Ec$!#@13!&/8$;U!#u,13!#Q3:@!#}4<=!#Q,H!~|DR!~|2V!v/=E!v/?OQ!#:_6!v/&;GQ:B!v08L!#KK83Q!#wt8!uY=!uS;R!xYGU!uP?QQ!#N/=;8Q:S!#Ex1B!#Ex:P!xm%W!#Ex=CO1Q;Wp+01b!#ld@4Q!-Bm$!#ld&;Xp!#qO&f=Q;X!#F?6!#4MeR!#4MFS!#4M;!sI$!#AB,:s!#sxI;!#sx$!#k34=O1Q;Up+01\!#@|:!#4j8!#4h&3!#4h4n01122010501!$1e/1p!&hj&YO!%3=$2i373LC!s3$37!$aO?9U!$aF$!%_k'!$NZ'2GQ9LO1g01mCQ!$d#/2O6!$|t$!s7$!$kP';Y!%i$$Q9Bg01nPS;ZQ!$kd+;[O6Q31Q9DQ9I!$f'0H!zT'!-;2+!#H#$!-;,=!sG'!s8%QQ2R!s8$!-4}7!#Ht+!#9H'7!%`Z%!#Fo$@O1!s3$!tW3f0O2S;\!-<\>!$i4'2!$i4,1nO2S;]Q;]O3S;^!tx3Q!s9$!-6x8!sT%O2S;_O2S;`!u$+2!~+'P!$ok+O1S;a!{F&!va4!xV&!vd4S;b!u8+f0O2Q!t3-;!$j6%2R!v5'7\!|K$b!uk0!uh+!#JG$c!uS+!}T$!uM$;_!w4-!$j,${!-9P$!u2-d!w<&!t,%!sn-!tO&A!vE3;\!x40!$r>&!uo5@!uo8e!u</!sM+S;f!tG3@!tG+S;g!wi2!{l,2S;hO2S;i!+>w$KQ31Q;fQ;i!}|$!s4$gQ;hp!$Hc&B!'z|+!tY/;!'jt%!t82;d!zr,eQ2YQ9@!}D$oSS;j!$u_4O6!yp$YO1f=O6Q2P!sV&20lS;k!sV81m!sV%1!}j$Q!}X$9De!#5g%!}Y%!{F+3!{F/oO2S;lQ;lO3S;m!}{$!#5s&!$tA-6O1Q9E!$=`07O!$=`37O!$=`;:!#?R<7!$=`6EQ9E!$=`=;nO1Q:VO3S;!+Az$1f3!#3z+!{5$O!%m0-!#3,0B!#3,$!sa3f!s\32!$In39sQ9z!vB,9|O1Q:!,AP+6Q9Z!#9i/!#K>+:3Q!$<j23oQ1U!#4I$p!sz+p!#vU$f0O3S;q!w$'!sC-;!sC'rQ1FQ!$7e@;MQ:DO2S;s!#;w8HQ!$6y&f!$6q%;tO!$1V/f5!#L-%u!#o_A4O!$?Z+!#ER+5Q!#o,=!#?[2<!+|l%;v!vo+=Q:!-SJ/!$60';w!v~/i382E!$;d$8f1!#Eh0!vY-=!tB'!w;%xO3S;y!#?k29~Q!#oh-!v}@OQ:}O2S;z!v};1!$+u,LO1!$?w,!vL':B!w?&{!w?1!tw&5O!$B&%;|!#DWBH!wH0!}=-5Q!#k,:!wH3>!+~#%;}!wH+?Q!#m+$~!wK6<!{K0!wE&0!w?6!'L3&S<!$1W6!#k[D!w5&QQ;;O2S<2!w5GO!w5+O!w5/S!w5%<3!w57!v$,6!,Le%<!$E1%<5Q!#h&=;?!~d,!sq5!$#o%:O2S<6!s|%7!sK3Af@!s@%8!'7->!sS&7Q1:!u3':f8Q1<g022E!#HA$S<9O1S<:g022fS<;!s<'<i392y'n0113300030010139!s'$!st/<;!${b%<=Q3KQ!su%>!s^9i3:2x'!#7O'!sB&:!s'$!#G=&!~Q,!ws$4S<?!ut37!#~y%!vA$!v#&A!sK3BfA!s@%B!'9e+Q<@fA!'9f?9!tU=C!t038!#yj%!#Ld&<D!sH3C!'5F$S<E!':G,8fCO3S<!#6H$1f9fD!'5R':!yw'1!#x]%!uX$GfE!|n+1!#@}/XO!#9z5!se'!,#]$S<HfDO3S<If6f;f:!+<0&!tw1;!,9J%<JO2O3S<!'^A$Ef!&'a%!&&O+2!s00i3;1EpB01!--G-7=Q<7p!#o#&Q!za$!u3%BQ9q!t|'ep!#M/,S<!&tM$!#]N,38i3<2l!uL$3<i3=2b!s2%=!#P9H!#3U,:!#Nk%S<M!#3U6A!#3UE!#nr@{!#nM+!#nt,3Q:dO2Q;FQ;H!t^0?O1Q<JO3S<Ng023GS<!&TM$1f<Q;!wr$Pg023fS<QQ1UQ;v!#5m-}Q9N!#6$0;vf0O4!'MI$I!sW'}!'E=+!xX1=!,==%<R!{c+!'Sl$2FQ4E!{d0!s#$!{d'Sg024DS<TQ1}!|_$4EQ<OQ4E!#35$U!y#'>3HeqpB213>O2i3?2E!%='$?Q<NQ<P!xk8V!xk5!#S'50f3!#S/$Hfm!,q?$38!#`w61Q:kQ:!wM$Hf6f!&s1&!zZ$:oO1Q<!#?c&!-Ft-p!'2n&!z_0!#n%61Q:pQ!$7Z2;pQ;r!#B]5=!#B]$Q1FQ!$/B:!$/0$;MQ!$-x>!$-k$!$-S$!$-C$;tQ!$'53;u!#>4@!#BU;!#HU9E!#HU<B!#C%7;}O3Q!#>;6!#>85!#BW<?O1Q;xO!+&397@!-I`$!#zJ3;!+&6M!$+$&!#zG%;O!sm,<!$jK=!sg'1f9Q:!'Tt7p!$VM'<WQ:wO!#z50@!s9+;!#Vv&:w!#z5%AO!#z5CO!#z54!$2\%;3!#z5PC!#z50<O!$&:&<!$'5$<X!#z?S!$+0/C!$+0&;=!#z?U;|!w+&!#z?0R!vv%YO3S<Z!{M<!#`8-CO2O1S<[!#Fm?!{U+F!{U9!#Fw4@f?!#6C$\!#3P'AQ!tf%]!{bH!#Ft6B!#Ft%!{\<<!{\8>!{\Q=!{\/Q!sm,?!{\H<Q9_!{\;!%33$<^Q<X!{\2C!s9+<!z|'<X!{\&D!{\ER!{\5!ys+!{\QF!{\1?!{\+?!$2p$!{YSG!{Y1!&2@&9f@!$3hZ<5!{`8!&#?$<!$]iJ!,WI$!#K&,<7Q<E!#Fw-<?Q!#GY4D!,G5$!#GV0C!s]0CQ!#Fd4EfD!s]$!#Fa-!#F0+9fF!#F^6<GfGO!#FT8Z!#FT;<H!ss$!#Eu'G!#Eu@p!#Ep:!,[3$<!ts,DQ!vz,!#@'/p!#>C138!s+$<p!#EaX<!#Ea%!~B<6!~B88!~BQ7O!$6A89!~BH6Q:e!~B;!$\J$<`Q:u!~B2=!s9+!$6/':u!'Ld/!~B@L!~B5!$5A'!~BQ!$NG/!,v[%8Q:w!~;T!$H5/C!#<W+!$6/`;<O3S<a!}}H@!#:\$b!yI&!y^-AO1Q<RO3S<cQ!#J\'>!t'&dQ!#JW%}!#9P-!#JW0BO1Q;}!#JW2}!#JW=?f>O4O2Q<SQ!#I{0!#Iq%!#Ij&p!#Id%cQ<d!|_H!#Ia>Jfo!#Ia<!{t%!|r$;KQ!$5[2;pQ!#d?'!#d'$!$33=!#cx:!#H~79Q!$2Z7!#bB0p!#Fc6!#au4;I!#auE;JQ!#aj:!to8I!}s,<W!$011@!$01<!#`-?<!$2<6!#_qD;JQ!#_f:!u18Y!u1-^!u12C!u1>!#V>5p!#7OR!#Uu4;I!#UuE;J!#Uu;!uY8!$4o,<`!uY2=!uY>!#S+o!$3g5!|?6!$0N<!|?;!sI$:9!$0N@f3O!#Q=6!$]M2!${T8p+02?!#Q37<JO3!#Va'p!#HO1!}HMR!}HGS!}H<!ux%IQ!#82=<b!$Wm%!#KV64Q!$`08!#8@%!#6T'!uW<!}h>R!}hGS!}h<!uQ%YQ!#N;=<[!$RC$!s4%:_Q<\!#hpE6!#hp/7Q<:Q<<!#hIB7Q<=Q!#h8:!#h2PQ<7Q<8!#Fv-6f@!#gN?8!sq=AQ<B!#G2,7fBO3Q<F!#G%%!u7$<!$^U&!#Fw0W!#fM>!+sc$fCO3f6f:f9!#fG8:!,wp%<e!sp%012EfD!#GMS!$V@$D!#GM$\O3Q!#R6&!#=b3!#6lnR!#6lFS!#6l;!z]%bQ!%6t=:<!#B&4>O1Q<eO3S<f!#B&+;!$gJ$<g!#B&%<J!#]2,!#B&1!#fN$f0O4f!'d7&!sW%!#B&+;v!#AnKfQ<g!w2B!#8E8!#8C&4!#8C:!$8XL3=Q!%vw5p!'V[%!#dQ+!&%o$p+01BQ!$+F%!/,-&nQ9?Q;mp!%pQ$O1Q;Z!s5-!zL%!$=R%O4O4Q9=g024`S<hp+02!$-,%!%q^'1m!xM$!+Tw'q!$3R0f!%0@2!,0;0!%[x%!,Eu7\!&Udd!%[a$bO2S<i!&R\mkQ3hQ<i!sr3:\O!,?eZ`f!-]],f!-]TG!ww$p+01nQ9Tftf|!-]Y'!wS51!wS%!wu$O2e!sE&9<O2Q9`!x3%!%ey:9bQ9dQ9fQ!%cq19iQ!%c3zw!%qY-!sB1!%cA-!s/&^!&^D2!&]dG9\!%r5-f5Q3[!%cI5!&o\&5v!sT/!zVd!%q]$!%rQK!&\IhkQ5w!&\In!&\>%!%c>J!&[ib!%s=,9l!%s=4!%cF\!u8,!~SD!%c8~1!%sl&1!%sl-4!%sl'5~!%c3%f7f3O2Q9oQ9^Q!#Z5$1f!%cb&6!%c&mp+02EQ2MQ!%bu'!%bp~!%bpWO4!+\/$ofCO6!&AJ%m!#5<%g0264!s2%!%6'&[i3@3EsbpB013@!#AB'!'tg,!#|H,!'y`11!sL:i3A5Emaps!s{$A!sUEB4Ere!sT%B!sT?212!#DT$!0'A$m!s+$n!s+$ofFf0fBf>f:f1O:i3C2E!z<$3C!s^$b!s^-8!y`$!'HB%!'H-+26V!'H-27Ff2Q7!+;=$!'Gd87Ff4Q7g!#F>'cf0Q!'FO3L!s|'Q!'Es07kQ6uQ7E!'EU2<j!sW&{fHQ7l!#@P&f!'EH,!';c+E!'Hf2<k!t=,!'E/$j!sO55O6S<l!'Dv-7YQ7ZQ<jf0O6Q!'BY'7\Q7]Q!'AA%l!sn5!'A0&!'@z-7aQ!'?j%m!sW58O6!'?S1E!'?S-7fQ!'>9%s!sb59O6S<m!'>$0s!vI+KQ7t!'=s/7r!'4=+wQ1!'=Y&7n!tB%7pQ!'<Y,91!#nm,!s+-!#LF&!'<L+wQ!'<L+E!'<;4yQ!'<;+E!'<;-7sQ7z!&|_&3S<!s>$!sa&xQ90Q!';|&S<of0O3Q!';n'!&Lz%!tg41!se,!t$,2Q<n!td-<o!tJ$t!t/-3!td,xQ91Q!';{-!';n4jO2S<pQ<p!#OR/!';n>!&Jj%!sN&!';a$<p!';a&!}E$!-qK$l!ti$r!tR-3!';d4E!';S~!';S=!|+$!y4%GQ7k!ut0`Q<k!';S,<lO!';S5g!z<,j!z<&1{f!wL$!,r'%!sp$2nQ!+SD$!#;5%!wA&f0O2!sQ+i3D4!-uT&3Dg027_Q!'PY%1p+01]ffO6fF!#Uj'{!'Q/-!$OD%!sq$!tV&!'6u'^Q7U!'='5]!'6t%_Q7K!'='2_!'='/g!'<u$!'<G'!s4+!'='Ej!'<u$o!sb'!s4+!'6m16tQ7t!~l5:!s}%!&UU0cp!&h:%8uQ!&f=9pB!'Yy'm!s+$n!s+$!':46]Q7S!wK+!'@G=Q!'9l&!vG/^Q6tQ!'97$!'9Y+!s6&!'9]-!s91!':H<!&nS&!w?&!s6'!wD-!s92!ve2<mO3g0292foQ7jO!#vC&!&mz0!wV'S<q!&m~:!s@%5!s@38r!s@%!&mO7!s@$!&mO4!s=%q!,?,-!tf5pQ7kQ!+Zn%3S<r!tf%p!tf5!s@$5!s@38r!s@%8r!s@0!tf&r!tf%p!tf2!s=$!tA&!td'!z#1!'Mf&!$[R-1eO1Q8t!$[R/!&b]$!$[R/1fO!&bM;i!$9{;!,xp78tQ8t!&a5Fe!&a56a!&o23r!'Os-!w/%r!w/4!&mC&!#:i+s!w@%s!w@5s!&lp:<!&sQ%!&lp1!s=%q!,Br+!x~0!tJ$!~l$!#:i&S<t!tJ%t!tJ5t!tJ%t!tJ5t!tJ%t!tJ2!s=$!#;j&!xb6hp!'G&$!xb0iO1Q8z!xb1j!xb5j!xb=m!xb=j!xb7zQ8z!xbGi!xb7e!&m<3v!#@a%v!xb'5!&lB/!&ki0!+_O%3S<u!&km:!s@$!&km4!s=%!se&!xF1!t-%!#@S&!-vV$<v!t-%x!t-5v!t-%x!t-2!s=$!se&!x&5!&iI&!x&0mO1Q8~!x&1n!x&5n!x&<21!x&=n!x&7~Q8~!x&Gm!x&7i!&ku3z!#Ar%z!x&&8r!&k8&!vO-8of{Q93Q!+\q%3S<!&xo%!&jr1!s=%!sK&O2!sj3|Q<pQ!-+s%3S<!&wh%|!sj2!s=$!sK&!wJ22!u;$k!wJ1!$ku$6!$j^02!wJ422!wJ=5!$I/<2!$j^66Q96!wJF!xJ$!wJ4m!&jh3~Q98Q1q!/`O$!v3%~!v31!$y;,!$3`$@!sQ'!s4,Q!&[x$!vG%!#cK$O2S<yQ7!#ss'!wU$!sJ$!&Yw-!,P3'2f!s{$S<z!#F$$!s@,1f!&qz$!se+!&Z+3<{Q<z!sF,!&Z+42:CS<|!tF%!&Z/8pB!&Z&3<{pB!&Z&-p+024p!'4F$!#cm7M!'C`,N!&Gl>!%s[D8i!#^G'!,7q:mO6!/MlP`!$a3$Q3s!,rP4!'Qg0!{Q$25fvO!%%P%!s-&E!&=/-<y!&=/2!&pJ+;n!zF,6O2S<}!&m\4!#{?&!&m\03Q;!'8?-3S<~!&mV%<}f0O2S=!wq%!&mO%!&h+/3O1!sd3=!|V$3O2S=2Q12Q!sd&2g02:d!u[$!tw,5O2!tP%=2p+01l!$v]%=1!$v;%7\!&h=%Q6a!#Ln%7f:!s@+Q=1O1Q6`O3eQ1nQ=2O1S=3Q;ZQ!tS-4!+\x$!s}/!}@$!s}$1m!&jE+O!#My&7f2!}f,!t1$!sM+3!sM%eQ=3Q!t$81!%&d%!$~O+!t$0Q;kp!#sV&!vS-!sa+!t=%!sb+!t=C7\!%'i%!09t$!u?5>!sL+!t$&R!t$:fiQ2^O1fh!vJ6!%+Z$!%$6+!uH2j!uH<{Q2Y!tF&Y!tF:O<Q<~Q!#um$!zG1!~5$!,BR2XQ1!0Rt$!~'+!%~IE!#hk+!}p?!}g$8f0!#vl$112?f0!$Cd/!#xk$!#Td$!#s#6!uQ%2Q8nO2e!#e+%21fD!#e+&!#4x%!$J`$!~;%!tH$[p!#dy0!}m%!#dyYp!#dpGp!#dh`Gf0fCf?f;f2O:i3E3Er'pB213!#~,$!#do5!#}3'20!#}#%M!#zt'!sI%a!#gq6!#<`$!#Xv%!#Bu$OQ1fO2S=5g02<0!#5r%=5!#:y0p!+;,$fO3O1!#:z1!sj+!#:~-!sV+!#:b-Q<|!t?,fM!+fE$!+E`&U!+E`%OO!+E`,Np!+>x&T!ug$!+E`1QO2!$de$!+a^$m!wF+!#;a+!x`5n!v62!sL9o!sLH`!sL7!w&-4i3F3HPG!x4$Fi3G2FV!s2$Gi3H3HrapB013Hi3I3Hb!s3%!+a_2!tG-i3J3HAL!sg$J!sS$5i3K2LC!s2$K!s_=!u$%i3L2NZ!sR$L!sREM5HreqF!sU$M!sUEN4H!08e%3N!sTEO3Hp!#:d$O!sSC!s+$F!v3?P2PH!v2$Pi3Q1h!s1$Q!t'$6i3R2T!$/+$Ri3S2T!}9$3S!y?2!~,4i3T2T!$01$T!|U7!sR1U2T1!sR$U!sRC!v8EV1!x<%V!sQ?!$1~&2Hi3W2S!uW%Wi3X2S!uW%X!t7EY2S!uW%Y!{PCi3Z2S!uW%Z!sR?!$qG$[4HKa!#uj$[i3\3Hcl!s3$!+n`$!-&?%!ss$!$Mg$Pi3]2HL!s8$]i3^2HK!s2$^!sD$!#61$:i3_3ev!#tN$_!s+$!#gf$ci3`2mo!s8$`!s+$Di3a1!st%ao").
Qed.

(* [comment removed for export] *)
Lemma abovef_went a len : 0 < a -> 0 < len -> a + mmap_len len <= alloc_ceiling ->
  abovef (Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) = gabove (a, len).
Proof.
  intros Ha Hl Hc. pose proof alloc_ceiling_lt. pose proof (mmap_len_ge len Hl).
  unfold abovef, gabove, ghi, glo, gsz. cbn [fst snd]. rewrite !unsigned_lit by lia. reflexivity.
Qed.

Lemma ln_mmap_rw L pbrk mo rsp mo' evs len x :
  KL L pbrk mo -> LN L mo -> 0 < len < LEN_MAX ->
  nstep (NMmap 0 len PROT_RW MAPF) mo rsp mo' evs -> dec_mmap (ld_atop L) len [] rsp = Some x ->
  LN (event_post L (EMmap 0 len PROT_RW MAPF) (mm_val x)) mo'.
Proof.
  intros HK HL Hlen Hst Hd. pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen. pose proof alloc_ceiling_lt as Hcl.
  pose proof (KL_atop_range _ _ _ HK) as HKat. pose proof (KL_atop_lt _ _ _ HK) as HKlt.
  destruct (nstep_dec_mmap (ld_atop L) len [] mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(constructor) ltac:(rewrite (kl_atop _ _ _ HK); lia) Hst) as (_ & _ & x' & Hd' & Hx).
  rewrite Hd in Hd'. assert (x' = x) by congruence. subst x'.
  rewrite (mm_post_eq L len PROT_RW (mm_val x)) by (right; reflexivity).
  destruct x as [e|a]; cbn [mm_val].
  - destruct Hx as [-> ->]. rewrite (is_err_neg ENOMEM) by (unfold ENOMEM; lia). exact HL.
  - destruct Hx as (Hok & _ & E). destruct (mmap_ok_not_err _ _ _ _ Hok ltac:(lia) (proj2 HKlt)) as [NE Ha]. rewrite NE.
    change (PROT_RW =? PROT_NONE) with false. cbv iota.
    apply mmap_addr_ok_true in Hok as [(A1 & A2 & A3) _].
    pose proof HL as (C & ST & HBR). split; [|split].
    + rewrite E. cbn [vm_maps]. rewrite kcnt_cons, lcnt_add_group, (abovef_went a len) by lia. lia.
    + rewrite E. exact ST.
    + rewrite E. cbn. exact HBR.
Qed.

Lemma ln_mmap_none L pbrk mo rsp mo' evs len x :
  KL L pbrk mo -> LN L mo -> 0 < len < LEN_MAX ->
  nstep (NMmap 0 len PROT_NONE MAPF) mo rsp mo' evs -> dec_mmap_none (ld_atop L) len [] rsp = Some x ->
  LN (event_post L (EMmap 0 len PROT_NONE MAPF) (mm_val x)) mo'.
Proof.
  intros HK HL Hlen Hst Hd. pose proof (mmap_len_ge len ltac:(lia)) as ML. unfold LEN_MAX in Hlen. pose proof alloc_ceiling_lt as Hcl.
  pose proof (KL_atop_range _ _ _ HK) as HKat. pose proof (KL_atop_lt _ _ _ HK) as HKlt.
  destruct (nstep_dec_mmap_none (ld_atop L) len [] mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(constructor) ltac:(rewrite (kl_atop _ _ _ HK); lia) Hst) as (_ & _ & x' & Hd' & Hx).
  rewrite Hd in Hd'. assert (x' = x) by congruence. subst x'.
  rewrite (mm_post_eq L len PROT_NONE (mm_val x)) by (left; reflexivity).
  destruct x as [e|a]; cbn [mm_val].
  - destruct Hx as [-> ->]. rewrite (is_err_neg ENOMEM) by (unfold ENOMEM; lia). exact HL.
  - destruct Hx as (Hok & _ & E). destruct (mmap_ok_not_err _ _ _ _ Hok ltac:(lia) (proj2 HKlt)) as [NE Ha]. rewrite NE.
    change (PROT_NONE =? PROT_NONE) with true. cbv iota.
    apply mmap_addr_ok_true in Hok as [(A1 & A2 & A3) _].
    pose proof HL as (C & ST & HBR). split; [|split].
    + rewrite E. cbn [vm_maps]. rewrite kcnt_cons, lcnt_add_meta. replace (mabove (a, len, 0)) with (gabove (a, len)) by reflexivity.
      rewrite (abovef_went a len) by lia. lia.
    + rewrite E. exact ST.
    + rewrite E. cbn. exact HBR.
Qed.

(* [comment removed for export] *)
Lemma dec_mmap_fixed_errno : forall addr len rsp x,
  dec_mmap_fixed addr len rsp = Some x -> match x with FxKept e | FxLost e => errno_of (eff_ret rsp) = Some e | FxDone => True end.
Proof.
  intros addr len [r ws zs us cs ci] x H. unfold dec_mmap_fixed in H. cbn [eff_ret].
  destruct ws; [|discriminate]. destruct zs; [|discriminate]. destruct us as [|[a n] [|]].
  - destruct cs; [|discriminate]. destruct (errno_of r); [|discriminate]. injection H as <-. reflexivity.
  - destruct cs; [|discriminate]. destruct (_ && _); [|discriminate].
    destruct (errno_of r); [injection H as <-; reflexivity|]. destruct (bv_eqb r _); [|discriminate]. injection H as <-. exact I.
  - discriminate.
Qed.

Lemma fixed_gate_facts : forall L cur pbrk mo,
  KL L pbrk mo -> ld_brk L = BPGuard cur ->
  let h := m_vmmaps mo in let a := round_up_pg cur in
  a = cur /\ cur = bv_unsigned (vm_start_brk h)
  /\ 0 < a /\ a + 2 * PGSZ <= ld_atop L /\ a mod 4096 = 0
  /\ region_free (vm_reserved h) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true
  /\ map_contains (vm_maps h) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true.
Proof.
  intros L cur pbrk mo HK Hph h a. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_lt _ _ _ HK) as HKlt.
  pose proof (kl_phase _ _ _ HK) as Kph. rewrite Hph in Kph. destruct Kph as (Ecur & Ebrk & Epbrk & Ereg & Hceil & (e0 & He0 & He0l & He0h) & Dg & Dm).
  pose proof (kl_start _ _ _ HK) as (S1 & S2 & S3 & S4). fold h in Ecur, Ebrk, He0, S1, S2, S3, S4.
  assert (Ha : a = cur). { subst a. apply round_up_pg_aligned. rewrite Ecur. exact S2. }
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; unfold PGSZ in *; lia).
  assert (Un : bv_unsigned (Z_to_bv 64 PGSZ) = PGSZ) by (apply unsigned_lit; unfold PGSZ; lia).
  split; [exact Ha|]. split; [exact Ecur|]. split; [lia|]. split; [lia|]. split; [rewrite Ha, Ecur; exact S2|]. split.
  - (*                TRIAL sem727: kl_resv_top is two-sided (the vDSO pair sits 4 pages or more above start_brk),
       so the guard page [start_brk, start_brk + PGSZ) misses every reserved entry, as in KEv. *)
    apply region_free_sep. intros e He. rewrite Ua, Un, Ha, Ecur.
    destruct (kl_resv_top _ _ _ HK e He) as [E|E]; [left; exact E| right; fold h in E; unfold PGSZ in *; lia].
  - unfold map_contains. apply existsb_exists. exists e0. split; [exact He0|]. rewrite Ua, Un. unfold elo, ehi in He0l, He0h.
    rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; lia). reflexivity.
Qed.

Lemma ln_mmap_fixed L pbrk mo rsp mo' evs cur z :
  KL L pbrk mo -> LN L mo -> ld_brk L = BPGuard cur ->
  nstep (NMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) mo rsp mo' evs ->
  LN (event_post L (EMmap (round_up_pg cur) PGSZ PROT_NONE MAPFX) z) mo'.
Proof.
  intros HK HL Hph Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (kl_atop _ _ _ HK) as HKtop.
  destruct (fixed_gate_facts L cur pbrk mo HK Hph) as (Ea & Ecur & Pa & Ca & Aa & Rf & Mc).
  set (a := round_up_pg cur) in *.
  pose proof (NF_mmap_fixed a mo Pa ltac:(rewrite <- HKtop; unfold PGSZ in *; lia) Aa Rf Mc _ _ _ Hst) as NE.
  pose proof (nstep_mmap_fixed_inv a mo rsp mo' evs Pa ltac:(rewrite <- HKtop; unfold PGSZ in *; lia) Aa Rf Mc Hst) as (_ & _ & x & Hd & Hx).
  pose proof (dec_mmap_fixed_errno _ _ _ _ Hd) as HE.
  destruct x as [e| |e]; [rewrite NE in HE; discriminate| | rewrite NE in HE; discriminate].
  assert (POST : forall z, event_post L (EMmap a PGSZ PROT_NONE MAPFX) z = set_brkph BPLive (set_brkreg (Some (a, 2 * PGSZ)) L)) by reflexivity.
  rewrite POST. pose proof HL as (C & ST & HBR). split; [|split].
  - rewrite Hx. cbn [vm_maps]. rewrite lcnt_set_brkph, lcnt_set_brkreg. exact C.
  - rewrite Hx. exact ST.
  - rewrite Hx. cbn. intros b l E. injection E as <- <-. rewrite Ea. exact Ecur.
Qed.

(* [comment removed for export] *)
Lemma ln_munmap L pbrk mo rsp mo' evs a l0 len z :
  KL L pbrk mo -> LN L mo -> In (a, l0) (ld_groups L) -> (len = l0 \/ len = round_up_pg l0) ->
  nstep (NMunmap a len) mo rsp mo' evs ->
  LN (event_post L (EMunmap a len) z) mo'.
Proof.
  intros HK HL Hin Hlen Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_range _ _ _ HK) as HKat.
  pose proof (kl_groups _ _ _ HK a l0 Hin) as (A1 & A2 & A3 & A4 & A5 & A6). unfold LEN_MAX in A1.
  pose proof (mmap_len_ge l0 ltac:(lia)) as ML.
  assert (Hnn : mmap_len (mmap_len l0) = mmap_len l0) by (apply mmap_len_of_aligned; [lia| apply mmap_len_aligned]).
  rewrite round_up_pg_eq in Hlen. fold (mmap_len l0) in Hlen.
  assert (Hlen3 : 0 < len < 2^64 /\ mmap_len len = mmap_len l0).
  { destruct Hlen as [-> | ->]; [split; [lia| reflexivity]| split; [lia| exact Hnn]]. }
  destruct Hlen3 as [Hlen1 Hlen2].
  pose proof (nstep_munmap_exact a len l0 mo rsp mo' evs A2 ltac:(unfold PGSZ in A3; exact A3) ltac:(lia) ltac:(lia) Hlen1 Hlen2 (kl_wf _ _ _ HK) A5 Hst) as Emaps. (*                TRIAL sem727: + kl_wf (LB_Kernel vmwf form) *)
  (*                TRIAL sem727: nstep_dec_munmap (Lib/Decode, LPS         ) asks the other entries to be positive
     and apart from the unmapped one; from kl_wf, exactly as Spec/KEv discharges it. *)
  destruct (nstep_dec_munmap a len mo rsp mo' evs ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(intros q Hq9 Hqne;
                    assert (HinA : In (Z_to_bv 64 a, Z_to_bv 64 (mmap_len len)) (vm_maps (m_vmmaps mo)))
                      by (rewrite Hlen2; exact A5);
                    destruct (pwdisj_In _ _ _ (proj2 (kl_wf _ _ _ HK)) Hq9 HinA) as [Eq|Dq];
                    [exfalso; exact (Hqne Eq)
                    | split; [exact Dq
                             | pose proof (proj1 (kl_wf _ _ _ HK) q Hq9) as Wq; unfold elo, ehi in Wq; lia]])
              Hst) as (_ & _ & x & _ & Hx).
  unfold went, wz in A5.
  assert (NOTSAME : mo' = mo -> False).
  { intros ->. assert (HinR : In (Z_to_bv 64 a, Z_to_bv 64 (mmap_len l0)) (map_remove (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a))) by (rewrite <- Emaps; exact A5).
    unfold map_remove in HinR. apply filter_In in HinR as [_ HinR]. cbn [fst] in HinR. rewrite bv_eqb_refl in HinR. discriminate. }
  destruct x as [e|[|]]; [destruct Hx as [_ E]; destruct (NOTSAME E)| | destruct Hx as [E _]; destruct (NOTSAME E)].
  destruct Hx as [_ E].
  change (event_post L (EMunmap a len) z) with (set_groups (g_remove a (ld_groups L)) L).
  pose proof HL as (C & ST & HBR). split; [|split].
  - rewrite E. cbn [vm_maps].
    pose proof (kcnt_map_remove _ _ _ A5) as K. rewrite (abovef_went a l0) in K by lia.
    pose proof (kl_distinct _ _ _ HK) as ND. apply List.NoDup_app_remove_r in ND.
    rewrite (lcnt_remove_group L a l0 ND Hin). lia.
  - rewrite E. exact ST.
  - rewrite E. cbn. exact HBR.
Qed.

(* [comment removed for export] *)
Lemma ln_mprotect L pbrk mo rsp mo' evs b l k z :
  KL L pbrk mo -> LN L mo -> In (b, l, k) (ld_metas L) -> (2 + k) * PGSZ <= round_up_pg l ->
  nstep (NMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) mo rsp mo' evs ->
  LN (event_post L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) z) mo'.
Proof.
  intros HK HL Hin Hk Hst. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_range _ _ _ HK) as HKat.
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _). unfold LEN_MAX in A1.
  rewrite round_up_pg_eq in Hk. fold (mmap_len l) in Hk.
  destruct (nstep_dec_mprotect (b + (1 + k) * PGSZ) PGSZ mo rsp mo' evs ltac:(unfold PGSZ in *; lia) ltac:(unfold PGSZ; lia) ltac:(vm_compute; reflexivity) Hst) as (_ & _ & x & _ & Hx).
  assert (LC : forall L', (L' = L \/ L' = set_metas (map (bump_meta (b + (1 + k) * PGSZ)) (ld_metas L)) L) -> lcnt L' = lcnt L /\ ld_brkreg L' = ld_brkreg L).
  { intros L' [-> | ->]; [auto|]. split; [apply lcnt_bump| reflexivity]. }
  assert (POST : event_post L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) z = L
                 \/ event_post L (EMprotect (b + (1 + k) * PGSZ) PGSZ PROT_RW) z = set_metas (map (bump_meta (b + (1 + k) * PGSZ)) (ld_metas L)) L).
  { unfold event_post. destruct ((z =? 0) || (z =? TWO64 - ENOSYS)); auto. }
  destruct (LC _ POST) as [E5 E6].
  destruct x as [e|[|]].
  - destruct Hx as [_ ->]. apply (LN_frame L _ mo); auto.
  - destruct Hx as (_ & _ & E). apply (LN_frame L _ mo); try assumption; rewrite E; reflexivity.
  - rewrite Hx. apply (LN_frame L _ mo); auto.
Qed.

(* [comment removed for export] *)
Lemma mprotect_gate_facts : forall L pbrk mo b l k, KL L pbrk mo -> In (b, l, k) (ld_metas L) -> (2 + k) * PGSZ <= round_up_pg l ->
  let n := mmap_len l in let a := b + (1 + k) * PGSZ in
  0 <= a /\ a + PGSZ < 2^64 /\ a mod 4096 = 0
  /\ map_contains (vm_noaccess (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true
  /\ map_contains (vm_maps (m_vmmaps mo)) (Z_to_bv 64 a) (Z_to_bv 64 PGSZ) = true.
Proof.
  intros L pbrk mo b l k HK Hin Hk n a. pose proof alloc_ceiling_lt as Hcl. pose proof (KL_atop_range _ _ _ HK) as HKat.
  pose proof (kl_metas _ _ _ HK b l k Hin) as (A1 & A2 & A3 & A4 & Ak & Ak1 & A5 & A6 & Ana).
  rewrite round_up_pg_eq in Hk. fold (mmap_len l) n in Hk, A4, Ak1, A5, A6, Ana |- *.
  pose proof (mmap_len_pos_pg l ltac:(lia)) as Hnp. fold n in Hnp.
  assert (Ua : bv_unsigned (Z_to_bv 64 a) = a) by (apply unsigned_lit; unfold PGSZ in *; nia).
  assert (Un : bv_unsigned (Z_to_bv 64 PGSZ) = PGSZ) by (apply unsigned_lit; unfold PGSZ; lia).
  unfold PGSZ in A3. split; [unfold PGSZ in *; nia|]. split; [unfold PGSZ in *; nia|]. split.
  { subst a. unfold PGSZ in *. rewrite Z.add_mod, A3, Z.mod_mul by lia. reflexivity. }
  split.
  - destruct (Ana (1 + k) ltac:(lia) ltac:(lia)) as (e & He & Hel & Heh). unfold map_contains. apply existsb_exists. exists e. split; [exact He|].
    rewrite Ua, Un. unfold elo, ehi in Hel, Heh. subst a. rewrite (proj2 (Z.leb_le _ _)) by lia. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
  - unfold map_contains. apply existsb_exists. exists (went b n). split; [exact A5|]. rewrite Ua, Un. unfold went, wz. cbn [fst snd].
    rewrite !unsigned_lit by (unfold PGSZ in *; lia). rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; nia). rewrite (proj2 (Z.leb_le _ _)) by (unfold PGSZ in *; nia). reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma gm_nonneg L pbrk mo : KL L pbrk mo -> 0 <= gm L.
Proof.
  intros HK. unfold gm.
  assert (G1 : forall l : list (Z * Z), (forall g, In g l -> 0 < snd g) -> 0 <= fold_right Z.add 0 (map (fun g : Z * Z => mmap_len (snd g)) l)).
  { induction l as [|a l IH]; cbn; intros H; [lia|]. pose proof (H a (or_introl eq_refl)). pose proof (mmap_len_ge (snd a) ltac:(lia)).
    specialize (IH ltac:(intros; apply H; right; assumption)). lia. }
  assert (G2 : forall l : list (Z * Z * Z), (forall m, In m l -> 0 < snd (fst m)) -> 0 <= fold_right Z.add 0 (map (fun m : Z * Z * Z => mmap_len (snd (fst m))) l)).
  { induction l as [|a l IH]; cbn; intros H; [lia|]. pose proof (H a (or_introl eq_refl)). pose proof (mmap_len_ge (snd (fst a)) ltac:(lia)).
    specialize (IH ltac:(intros; apply H; right; assumption)). lia. }
  specialize (G1 (ld_groups L) ltac:(intros [b l] Hin; cbn; pose proof (kl_groups _ _ _ HK b l Hin); lia)).
  specialize (G2 (ld_metas L) ltac:(intros [[b l] k] Hin; cbn; pose proof (kl_metas _ _ _ HK b l k Hin); lia)).
  lia.
Qed.

(* [comment removed for export] *)
Definition NMAX : Z := 2^17.
Definition RMAX : Z := 2^29.

Lemma band_arith : (NMAX + 1) * (RMAX + 4095) + 2^35 <= CEIL - FLOOR.
Proof. rewrite CEIL_val, FLOOR_val. unfold NMAX, RMAX. cbn. lia. Qed.
(*                TRIAL sem727 (NEW): the band count with the vDSO pair's 2 (N_band_le). *)
Lemma band_arith2 : (NMAX + 2 + 1) * (RMAX + 4095) + 2^35 <= CEIL - FLOOR.
Proof. rewrite CEIL_val, FLOOR_val. unfold NMAX, RMAX. cbn. lia. Qed.

(* [comment removed for export] *)
(*                TRIAL sem727 (statement change): + 2. At 727298f3 vm_reserved = R0 ++ rx (KLink kl_resv): the
   image part R0 ends below start_brk, so out of the band, but the vDSO pair rx (at most 2 entries) sits under
   min (mmap_base, alloc_top) and can be inside it. LB_Embed takes the 2 into its N (band_arith2). *)
Lemma N_band_le L pbrk mo : KL L pbrk mo -> LN L mo ->
  Z.of_nat (length (List.filter in_band_b (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)))) <= lcnt L + 2.
Proof.
  intros HK (C & (S1 & _ & _ & _) & _).
  rewrite filter_app, length_app, Nat2Z.inj_add.
  assert (R0 : (length (List.filter in_band_b (vm_reserved (m_vmmaps mo))) <= 2)%nat).
  { pose proof (kl_resv _ _ _ HK) as (Rl & rx & ER & _ & HR0 & _ & Hrx & _).
    rewrite ER, filter_app, length_app.
    assert (G : forall e, In e Rl -> in_band_b e = false).
    { intros e He. specialize (HR0 e He). unfold in_band_b, ghi, glo, gsz. unfold ehi in HR0.
      rewrite andb_false_iff. right. apply Z.ltb_ge. unfold PGSZ in S1. lia. }
    assert (Z0 : length (List.filter in_band_b Rl) = 0%nat).
    { revert G. clear. induction Rl as [|e r IH]; intros G; [reflexivity|]. cbn. rewrite (G e (or_introl eq_refl)). apply IH.
      intros e' He'. apply G. right. exact He'. }
    pose proof (length_filter_le in_band_b rx). lia. }
  assert (M : (length (List.filter in_band_b (vm_maps (m_vmmaps mo))) <= length (List.filter abovef (vm_maps (m_vmmaps mo))))%nat).
  { clear. induction (vm_maps (m_vmmaps mo)) as [|e r IH]; cbn; [lia|].
    unfold in_band_b at 1. unfold abovef at 1. destruct (glo e <? CEIL); cbn; destruct (FLOOR <? ghi e); cbn; lia. }
  unfold kcnt in C. lia.
Qed.
